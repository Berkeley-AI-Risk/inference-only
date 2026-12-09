/* Row-accumulator kernel of fx_bf16.py (issues 368 and 486). See that file for the definition.
 * Built on first use: cc -O3 -shared -fPIC -o <cache>/fx_kernel-<hash>.so fx_kernel.c -lpthread -lm */
#include <math.h>
#include <pthread.h>
#include <stdint.h>

static double round_bf16(int64_t acc, int64_t lsb) {
    /* acc * 2^lsb -> nearest BF16 value, ties to even. BF16's smallest step is 2^-133. */
    if (acc == 0) return 0.0;
    int neg = acc < 0;
    uint64_t a = neg ? (uint64_t)(-acc) : (uint64_t)acc;
    int p = 63 - __builtin_clzll(a);
    int64_t shift = p - 7;
    if (lsb + shift < -133) shift = -133 - lsb;
    uint64_t q;
    int64_t te;
    if (shift <= 0) { q = a; te = lsb; }
    else if (shift > 62) return neg ? -0.0 : 0.0;
    else {
        q = a >> shift;
        uint64_t rem = a & ((1ULL << shift) - 1), half = 1ULL << (shift - 1);
        if (rem > half || (rem == half && (q & 1))) q += 1;
        te = lsb + shift;
    }
    double v = ldexp((double)q, (int)te);
    return neg ? -v : v;
}

typedef struct {
    const int16_t *c, *exd, *S, *shb;
    const int32_t *ex_tok, *lsb_row;
    int64_t K, nb, t0, t1, R, r0, r1;
    int rhu, two, kind;
    float *out32; double *out64; int64_t *acc_out;
} job_t;

static void *work(void *arg) {
    job_t *j = (job_t *)arg;
    const int64_t K = j->K, nb = j->nb, R = j->R;
    for (int64_t i = j->r0; i < j->r1; i++) {
        const int16_t *Si = j->S + i * K, *shi = j->shb + i * K;
        for (int64_t t = j->t0; t < j->t1; t++) {
            const int16_t *ct = j->c + t * K, *et = j->exd + t * nb;
            int64_t acc = 0;
            if (!j->two) for (int64_t k = 0; k < K; k++) {
                int64_t s = Si[k], cj = ct[k];
                if (s != 0 && cj != 0) {
                    int64_t p = cj * s;
                    int64_t sh = (int64_t)shi[k] + (int64_t)et[k >> 5];
                    if (sh <= 0) acc += (int64_t)((uint64_t)p << (-sh));
                    else if (sh < 40) acc += j->rhu ? ((p + ((int64_t)1 << (sh - 1))) >> sh) : (p >> sh);
                    else if (!j->rhu && p < 0) acc -= 1;
                }
            }
            else for (int64_t b = 0; b < nb; b++) {
                /* two stages: each product is aligned by its weight's exponent only and the block of 32 is summed;
                 * the block sum is then shifted by the block's activation exponent difference and added */
                int64_t bs = 0;
                for (int64_t k = 32 * b; k < 32 * b + 32; k++) {
                    int64_t s = Si[k], cj = ct[k];
                    if (s != 0 && cj != 0) {
                        int64_t p = cj * s, sh = shi[k];
                        if (sh <= 0) bs += (int64_t)((uint64_t)p << (-sh));
                        else if (sh < 40) bs += j->rhu ? ((p + ((int64_t)1 << (sh - 1))) >> sh) : (p >> sh);
                        else if (!j->rhu && p < 0) bs -= 1;
                    }
                }
                int64_t e = et[b];
                if (bs != 0) {
                    if (e <= 0) acc += bs;
                    else if (e < 63) acc += j->rhu ? ((bs + ((int64_t)1 << (e - 1))) >> e) : (bs >> e);
                    else if (!j->rhu && bs < 0) acc -= 1;
                }
            }
            int64_t lsb = (int64_t)j->lsb_row[i] + (int64_t)j->ex_tok[t];
            if (j->kind == 2) j->acc_out[t * R + i] = acc;
            else if (j->kind == 1) j->out64[t * R + i] = ldexp((double)acc, (int)lsb);
            else j->out32[t * R + i] = (float)round_bf16(acc, lsb);
        }
    }
    return 0;
}

/* rhu: bit 0 = round half up (else floor); bit 1 = two-stage shifts (per element, then per block of 32). */
void fx_kernel(const int16_t *c, const int16_t *exd, const int32_t *ex_tok, const int16_t *S, const int16_t *shb,
               const int32_t *lsb_row, int64_t K, int64_t R, int rhu, int kind, int64_t t0, int64_t t1,
               float *out32, double *out64, int64_t *acc_out, int threads) {
    if (threads < 1) threads = 1;
    if (threads > 256) threads = 256;
    if (threads > R) threads = (int)R;
    pthread_t th[256];
    job_t jobs[256];
    for (int n = 0; n < threads; n++) {
        jobs[n] = (job_t){c, exd, S, shb, ex_tok, lsb_row, K, K / 32, t0, t1, R, R * n / threads, R * (n + 1) / threads,
                          rhu & 1, (rhu >> 1) & 1, kind, out32, out64, acc_out};
        pthread_create(&th[n], 0, work, &jobs[n]);
    }
    for (int n = 0; n < threads; n++) pthread_join(th[n], 0);
}
