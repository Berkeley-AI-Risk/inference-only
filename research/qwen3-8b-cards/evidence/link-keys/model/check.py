"""Generate and run the LKA1 ProVerif experiments (internal review); verify every expected verdict.

Usage (internal review conventions, ProVerif 2.05):
    python3 check.py --out DIR [--proverif proverif] [--generate-only]
Each experiment's model and native log are written to DIR. The script prints every RESULT line
and exits non-zero unless each verdict matches the expectation listed here, in query order.
Security experiments: every security query true, every reachability witness false (reachable).
Controls (controls/*.pv, hand-written, no replication, reconstructTrace on): every query must be
"is false" (a concrete attack trace on the weakened design); "cannot be proved" is a mismatch.
"""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
V5 = "l:bitstring,s:bitstring,t:bitstring,kf:key,kr:key"
TWO = "l1:bitstring,l2:bitstring,s1:bitstring,s2:bitstring,t1:bitstring,t2:bitstring,k:key,k1:key,k2:key"

AGREE = [
    ("query %s; inj-event(KeyedR(l,s,t,kf,kr)) ==> inj-event(RunningF(l,t,kf,kr))." % V5, True),
    ("query %s; inj-event(KeyedF(l,s,t,kf,kr)) ==> inj-event(RunningR(l,t,kf,kr))." % V5, True),
]
UNIQUE = [
    ("query %s; event(KeyedF(l1,s1,t1,k,k1)) && event(KeyedF(l2,s2,t2,k,k2)) ==> s1 = s2." % TWO, True),
    ("query %s; event(KeyedR(l1,s1,t1,k,k1)) && event(KeyedR(l2,s2,t2,k,k2)) ==> s1 = s2." % TWO, True),
    ("query %s; event(KeyedF(l1,s1,t1,k,k1)) && event(KeyedF(l2,s2,t2,k2,k)) ==> false." % TWO, True),
]
NONCE = ("query l1:bitstring,l2:bitstring,s1:bitstring,s2:bitstring,t1:bitstring,t2:bitstring,k:key,j:bitstring; "
         "event(SealF(l1,s1,t1,k,j)) && event(SealF(l2,s2,t2,k,j)) ==> s1 = s2.")
REVEAL_SECRECY = [
    ("query %s; event(KeyedF(l,s,t,kf,kr)) && attacker(kf) ==> event(RevealF(l,t))." % V5, True),
    ("query %s; event(KeyedF(l,s,t,kf,kr)) && attacker(kr) ==> event(RevealF(l,t))." % V5, True),
    ("query %s; event(KeyedR(l,s,t,kf,kr)) && attacker(kf) ==> event(RevealF(l,t))." % V5, True),
    ("query %s; event(KeyedR(l,s,t,kf,kr)) && attacker(kr) ==> event(RevealF(l,t))." % V5, True),
    ("query attacker(activation).", True),
    ("query l:bitstring,s:bitstring,s2:bitstring,t:bitstring,k:key,j:bitstring,m:bitstring; "
     "event(AcceptR(l,s,t,k,j,m)) ==> event(SealF(l,s2,t,k,j)) || event(RevealF(l,t)).", True),
]
FS_SECRECY = [
    ("query attacker(activation) phase 1.", True),
    ("query %s; event(KeyedF(l,s,t,kf,kr)) && attacker(kf) phase 1 ==> false." % V5, True),
    ("query %s; event(KeyedF(l,s,t,kf,kr)) && attacker(kr) phase 1 ==> false." % V5, True),
    ("query %s; event(KeyedR(l,s,t,kf,kr)) && attacker(kf) phase 1 ==> false." % V5, True),
    ("query l:bitstring,s:bitstring,s2:bitstring,t:bitstring,k:key,j:bitstring,m:bitstring; "
     "inj-event(AcceptR(l,s,t,k,j,m)) ==> inj-event(SealF(l,s2,t,k,j)).", True),
]
WITNESS = [
    ("query %s; event(KeyedF(l,s,t,kf,kr))." % V5, False),
    ("query %s; event(KeyedR(l,s,t,kf,kr))." % V5, False),
    ("query l:bitstring,s:bitstring,t:bitstring,k:key,j:bitstring,m:bitstring; event(AcceptR(l,s,t,k,j,m)).", False),
]

FRESH = "new n:bitstring; new e:exponent;"
DLOG = "reduc forall x:exponent; dlog(exp(g,x)) = x."
DIES_REVEAL = ("(!DieF(lab,sA,exp(g,sB),pskAB,idA,idB,false)) | (!DieF(lab,sA,exp(g,sB),pskAB,idA,idB,true)) | "
               "(!DieR(lab,sB,exp(g,sA),pskAB,idB,idA)) | "
               "(!DieF(lbc,sB,exp(g,sC),pskBC,idB,idC,false)) | (!DieF(lbc,sB,exp(g,sC),pskBC,idB,idC,true)) | "
               "(!DieR(lbc,sC,exp(g,sB),pskBC,idC,idB))")
DIES_PLAIN = ("(!DieF(lab,sA,exp(g,sB),pskAB,idA,idB,false)) | (!DieR(lab,sB,exp(g,sA),pskAB,idB,idA)) | "
              "(!DieF(lbc,sB,exp(g,sC),pskBC,idB,idC,false)) | (!DieR(lbc,sC,exp(g,sB),pskBC,idC,idB))")
LATE_ALL = "out(net,(sA,sB,sC,pskAB,pskBC))"
SECURITY = AGREE + UNIQUE + [(NONCE, True)] + REVEAL_SECRECY + WITNESS

# name: (substitutions, [(query, expected verdict)], description)
EXPERIMENTS = {
    "honest": (dict(DIES=DIES_REVEAL), SECURITY,
               "secret statics and PSKs; some old sessions' keys disclosed"),
    "psk-public": (dict(DIES=DIES_REVEAL, PSKLEAK="out(net,(pskAB,pskBC));"), SECURITY,
                   "enrollment-time PSK compromise: both PSKs public from the start"),
    "dh-broken": (dict(DIES=DIES_REVEAL, DLOG=DLOG), SECURITY,
                  "discrete logs computable (quantum adversary): only the PSK layer remains"),
    "forward-secrecy": (dict(DIES=DIES_PLAIN, LATE=LATE_ALL), AGREE + FS_SECRECY + WITNESS,
                        "every static key and PSK disclosed after the handshakes and traffic"),
}
# Revision 2 controls (internal review review): minimal hand-written models, one file each. The revision-1
# controls (generated from the template with full replication) only gave "cannot be proved".
CONTROLS = {
    "ctl-release-master": ([False], "CONTROL: release design, card master and host generation, two boots"),
    "ctl-emulation-seed": ([False], "CONTROL: FPGA emulation entropy, die A booted twice with one seed"),
    "ctl-no-zeroize": ([False, False], "CONTROL: ephemerals survive the handshake, then long-term keys leak"),
}


def build(template, subs, queries):
    fill = dict(ENTROPY=FRESH, DLOG="", PSKLEAK="", LATE="0", LEAKE="", DIES="0")
    fill.update(subs)
    text = template.replace("QUERIES", "\n".join(q for q, _ in queries))
    for k in ["ENTROPY", "DLOG", "PSKLEAK", "LATE", "LEAKE", "DIES"]:
        text = text.replace(k, fill[k])
    return text


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--proverif", default="proverif")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--generate-only", action="store_true")
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--only", nargs="*")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    template = (HERE / "lka.pv.in").read_text()
    bad = 0
    runs = [(n, build(template, s, q), [w for _, w in q], what) for n, (s, q, what) in EXPERIMENTS.items()]
    runs += [(n, (HERE / "controls" / (n + ".pv")).read_text(), w, what) for n, (w, what) in CONTROLS.items()]
    for name, text, wants, what in runs:
        if args.only and name not in args.only:
            continue
        model = args.out / (name + ".pv")
        model.write_text(text)
        if args.generate_only:
            continue
        log = args.out / (name + ".log")
        with log.open("w") as fh:
            subprocess.run([args.proverif, str(model)], stdout=fh, stderr=subprocess.STDOUT, check=True, timeout=args.timeout)
        lines = [x for x in log.read_text().splitlines() if x.startswith("RESULT ")]
        print("%s (%s)" % (name, what))
        if len(lines) != len(wants):
            print("  expected %d RESULT lines, got %d" % (len(wants), len(lines)))
            bad += 1
        if name in CONTROLS:
            traces = log.read_text().count("A trace has been found.")
            print("  reconstructed attack traces: %d" % traces)
            bad += traces < len(wants)
        for line, want in zip(lines, wants):
            ok = line.endswith(" is true." if want else " is false.")
            bad += not ok
            print("  %s %s" % ("ok  " if ok else "BAD ", line))
    if not args.generate_only:
        print("VERDICT %s mismatches=%d" % ("PASS" if bad == 0 else "FAIL", bad))
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
