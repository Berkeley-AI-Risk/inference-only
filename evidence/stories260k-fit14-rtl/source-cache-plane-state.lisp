(in-package "SV")

(include-book "source-cache-plane-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Connect the primitive's memory and read equations to their source pins,
; then to the next pre-edge sample. The read uses the prior memory bit.

(defthmd s260-cache-wiring-words-have-the-core-addresses-and-result-bit
  (implies (and (4vec-p wa) (4vec-p ra) (4vec-p result) (4vec-p q))
           (equal (s260-cache-wiring-words prefix (list wa ra result q))
                  (list (4vec-zero-ext 14 wa) (4vec-zero-ext 14 ra)
                        (4vec-part-select (nfix (nth 4 prefix)) 1 result)
                        (4vec-zero-ext 32 q))))
  :hints (("Goal" :in-theory (e/d (s260-cache-wiring-words s260-plane-wiring-rhs
                           svexlist-eval svex-apply svex-eval-of-svex-call
                           s260-cache-variable-evaluation s260-crop-is-zero-extension
                           s260-string-wire-denotes s260-integer-quote-value svex-env-lookup)
                          (svex-eval 4vec-concat 4vec-part-select 4vec-zero-ext)))))

(defthmd s260-cropping-the-primitive-output-keeps-its-lowest-bit
  (equal (4vec-part-select 0 1 (4vec-zero-ext 32 q))
         (4vec-part-select 0 1 q))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-rsh
                             4vec-shift-core 4vec->upper 4vec->lower 2vec-p 2vec->val))))

(defthmd s260-any-known-physical-cache-address-has-a-binary-local-address
  (implies (integerp a)
           (and (equal (4vec-zero-ext 14 a) (loghead 14 a))
                (unsigned-byte-p 14 (4vec-zero-ext 14 a))))
  :hints (("Goal" :in-theory (e/d (4vec-zero-ext 4vec->upper 4vec->lower 2vec-p 2vec->val
                                  4vec 4vec-p-when-integerp bitops::unsigned-byte-p-of-loghead)
                                 (unsigned-byte-p)))))

(defthmd s260-primitive-cache-write-and-read-addresses-denote-from-source-pins
  (b* ((step (s260-instrumented-rise prior pins fixed))
       (sample (if postp (mv-nth 2 step) (mv-nth 1 step)))
       ((list wa ra data q) (s260-port-values (s260-plane-wiring-inputs prefix) sample)))
    (implies (member-equal prefix (s260-cache-planes))
             (equal (s260-port-values (s260-plane-wiring-outputs prefix) sample)
                    (list (4vec-zero-ext 14 wa) (4vec-zero-ext 14 ra)
                          (4vec-part-select (nfix (nth 4 prefix)) 1 data)
                          (4vec-zero-ext 32 q)))))
  :hints (("Goal" :use
            (stories260k-rtl-each-cache-primitive-receives-its-core-address-and-result-bit-and-drives-its-read-register
             (:instance s260-cache-wiring-words-have-the-core-addresses-and-result-bit
              (wa (nth 0 (s260-port-values (s260-plane-wiring-inputs prefix)
                        (if postp (mv-nth 2 (s260-instrumented-rise prior pins fixed))
                          (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
              (ra (nth 1 (s260-port-values (s260-plane-wiring-inputs prefix)
                        (if postp (mv-nth 2 (s260-instrumented-rise prior pins fixed))
                          (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
              (result (nth 2 (s260-port-values (s260-plane-wiring-inputs prefix)
                        (if postp (mv-nth 2 (s260-instrumented-rise prior pins fixed))
                          (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
              (q (nth 3 (s260-port-values (s260-plane-wiring-inputs prefix)
                        (if postp (mv-nth 2 (s260-instrumented-rise prior pins fixed))
                          (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))))
           :in-theory (union-theories
             '(s260-plane-wiring-inputs s260-child-paths s260-port-values
               4vec-p-of-svex-env-lookup binary-append endp atom eq (:e atom) (:e append)
               nth (:e zp) (:e binary-+) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defund s260-plane-bank-controls-in-range (prefix pre)
  (b* (((list we wa re ra) (s260-port-values (s260-cache-plane-gate-inputs prefix) pre)))
    (and (bitp (caddr prefix)) (bitp we) (bitp re)
         (implies (equal we 1) (unsigned-byte-p 15 wa))
         (implies (equal re 1) (unsigned-byte-p 15 ra)))))

(defund s260-expected-cache-plane-inputs (prefix pre)
  (b* (((list we wa re ra) (s260-port-values (s260-cache-plane-gate-inputs prefix) pre))
       (half (caddr prefix))
       (data (s260-core-pin "result" pre)))
    (list (s260-half-qualified-cache-enable we wa half) (s260-half-qualified-cache-enable re ra half)
          (4vec-zero-ext 14 wa) (4vec-zero-ext 14 ra)
          (4vec-part-select (nfix (nth 4 prefix)) 1 data)
          (s260-pin (append prefix "bp_reg_sync") pre)
          (s260-pin (append prefix "ram_MEM") pre))))

(defthmd s260-measured-cache-plane-inputs-denote
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (implies (and (member-equal prefix (s260-cache-planes))
                  (s260-plane-bank-controls-in-range prefix pre))
             (equal (s260-port-values (s260-child-paths prefix *s260-plane-inputs*) pre)
                    (s260-expected-cache-plane-inputs prefix pre))))
  :hints (("Goal" :cases ((equal (cadr prefix) "kc_mem_bank"))
           :use (stories260k-rtl-each-cache-plane-is-enabled-only-for-its-bank-and-half
            (:instance s260-primitive-cache-write-and-read-addresses-denote-from-source-pins (postp nil)))
           :in-theory (union-theories
             '(s260-plane-bank-controls-in-range s260-expected-cache-plane-inputs s260-cache-plane-gate-inputs
               s260-cache-read-enable-pin s260-cache-write-enable-pin s260-kv-field s260-core-pin s260-pin
               s260-plane-wiring-inputs s260-plane-wiring-outputs s260-child-paths s260-port-values
               unsigned-byte-p integer-range-p natp bitp eq endp atom binary-append consp
               (:e consp) (:e binary-append) (:e equal) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd s260-expected-cache-plane-inputs-are-in-range
  (b* (((list we re wa ra di q mem) (s260-expected-cache-plane-inputs prefix pre)))
    (implies (s260-plane-bank-controls-in-range prefix pre)
             (and (bitp we) (bitp re) (4vec-p di) (4vec-p q) (4vec-p mem)
                  (implies (equal we 1) (unsigned-byte-p 14 wa))
                  (implies (equal re 1) (unsigned-byte-p 14 ra)))))
  :hints (("Goal" :in-theory (enable s260-expected-cache-plane-inputs s260-plane-bank-controls-in-range
                             s260-half-qualified-cache-enable s260-core-pin s260-pin
                             s260-any-known-physical-cache-address-has-a-binary-local-address))))

(defthmd s260-cache-plane-data-outputs-frame-the-local-word-and-read-the-old-bit
  (b* ((fixed (s260-source-configuration))
       ((mv & pre post) (s260-instrumented-rise prior pins fixed))
       ((list we re wa ra di q mem) (s260-expected-cache-plane-inputs prefix pre)))
    (implies (and (member-equal prefix (s260-cache-planes))
                  (4vec-p (car pins)) (4vec-p (cadr pins))
                  (s260-plane-bank-controls-in-range prefix pre) (unsigned-byte-p 14 idx))
             (and (equal (4vec-part-select idx 1 (s260-pin (append prefix "ram_MEM") post))
                         (if (and (equal we 1) (equal idx wa)) (4vec-part-select 0 1 di)
                           (4vec-part-select idx 1 mem)))
                  (equal (4vec-part-select 0 1 (s260-pin (append prefix "DO") post))
                         (if (equal re 1) (4vec-part-select ra 1 mem)
                           (4vec-part-select 0 1 q))))))
  :hints (("Goal" :use
            ((:instance s260-measured-cache-plane-inputs-denote (fixed (s260-source-configuration)))
             (:instance s260-expected-cache-plane-inputs-are-in-range
              (pre (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
             (:instance s260-primitive-cache-write-and-read-addresses-denote-from-source-pins
              (fixed (s260-source-configuration)) (postp t))
             (:instance stories260k-rtl-kv-memory-reads-the-old-cache-bit-and-preserves-every-other-address
              (we (nth 0 (s260-expected-cache-plane-inputs prefix
                           (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
              (re (nth 1 (s260-expected-cache-plane-inputs prefix
                           (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
              (wa (nth 2 (s260-expected-cache-plane-inputs prefix
                           (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
              (ra (nth 3 (s260-expected-cache-plane-inputs prefix
                           (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
              (d (nth 4 (s260-expected-cache-plane-inputs prefix
                          (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
              (q (nth 5 (s260-expected-cache-plane-inputs prefix
                          (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
              (ram (nth 6 (s260-expected-cache-plane-inputs prefix
                            (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))))
           :in-theory (union-theories
             '(s260-plane-read-bit s260-plane-wiring-outputs s260-plane-wiring-inputs
               s260-port-values s260-child-paths
               s260-pin s260-cropping-the-primitive-output-keeps-its-lowest-bit
               binary-append nth endp atom eql (:e bitp) (:e consp)
               (:e binary-+) (:e zp) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd s260-equal-measured-port-vectors-agree-on-each-member
  (implies (and (equal (s260-port-values paths a) (s260-port-values paths b))
                (member-equal path paths))
           (equal (s260-pin path a) (s260-pin path b)))
  :hints (("Goal" :induct (s260-port-values paths a)
           :in-theory (union-theories '(s260-port-values s260-pin member-equal endp atom cons-equal)
                                     (theory 'minimal-theory)))))

(defun s260-cache-plane-register-contacts-p (prefixes ram-contacts read-contacts)
  (if (atom prefixes) t
    (and (member-equal (append (car prefixes) "ram_MEM") ram-contacts)
         (member-equal (append (car prefixes) "DO") read-contacts)
         (s260-cache-plane-register-contacts-p (cdr prefixes) ram-contacts read-contacts))))

(defthmd s260-every-plane-is-in-the-carried-cache-register-vector
  (s260-cache-plane-register-contacts-p (s260-cache-planes)
    (s260-cache-memory-contacts) (s260-cache-issue-carried-contacts))
  :hints (("Goal" :in-theory (union-theories
            '((:e s260-cache-plane-register-contacts-p) (:e s260-cache-planes)
              (:e s260-cache-memory-contacts) (:e s260-cache-issue-carried-contacts))
            (theory 'minimal-theory)))))

(defthmd s260-member-plane-is-in-the-carried-cache-vector
  (implies (and (s260-cache-plane-register-contacts-p prefixes ram-contacts read-contacts)
                (member-equal prefix prefixes))
           (and (member-equal (append prefix "ram_MEM") ram-contacts)
                (member-equal (append prefix "DO") read-contacts)))
  :hints (("Goal" :induct (s260-cache-plane-register-contacts-p prefixes ram-contacts read-contacts)
           :in-theory (union-theories '(s260-cache-plane-register-contacts-p member-equal atom)
                                     (theory 'minimal-theory)))))

(defthmd s260-each-cache-plane-ram-and-output-carry-to-the-next-released-sample
  (b* (((mv next & post) (s260-instrumented-rise prior pins fixed))
       (pre (mv-nth 1 (s260-instrumented-rise next (list 1 rx) fixed))))
    (implies (member-equal prefix (s260-cache-planes))
             (and (equal (s260-pin (append prefix "ram_MEM") pre)
                         (s260-pin (append prefix "ram_MEM") post))
                  (equal (s260-pin (append prefix "DO") pre)
                         (s260-pin (append prefix "DO") post)))))
  :hints (("Goal" :use
            (s260-every-plane-is-in-the-carried-cache-register-vector
             stories260k-rtl-cache-memory-and-operand-register-samples-carry-across-the-clock
             (:instance s260-member-plane-is-in-the-carried-cache-vector (prefixes (s260-cache-planes))
              (ram-contacts (s260-cache-memory-contacts)) (read-contacts (s260-cache-issue-carried-contacts)))
             (:instance s260-equal-measured-port-vectors-agree-on-each-member
              (paths (s260-cache-memory-contacts)) (path (append prefix "ram_MEM"))
              (a (mv-nth 1 (s260-instrumented-rise
                             (mv-nth 0 (s260-instrumented-rise prior pins fixed)) (list 1 rx) fixed)))
              (b (mv-nth 2 (s260-instrumented-rise prior pins fixed))))
             (:instance s260-equal-measured-port-vectors-agree-on-each-member
              (paths (s260-cache-issue-carried-contacts)) (path (append prefix "DO"))
              (a (mv-nth 1 (s260-instrumented-rise
                             (mv-nth 0 (s260-instrumented-rise prior pins fixed)) (list 1 rx) fixed)))
              (b (mv-nth 2 (s260-instrumented-rise prior pins fixed)))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-indexed-plane-is-in-its-cache-half
  (implies (and (natp n) (natp i) (< i n))
           (member-equal (s260-plane-path unit half i) (s260-list-planes n unit half)))
  :hints (("Goal" :induct (s260-list-planes n unit half)
           :in-theory (e/d (s260-list-planes) (s260-plane-path)))))

(defthmd s260-named-plane-of-either-cache-half-is-checked
  (implies (and (member-equal bank '(:kc :vc)) (bitp half) (natp i) (< i 16))
           (member-equal (s260-plane-path (s260-kv-memory-unit bank) half i) (s260-cache-planes)))
  :hints (("Goal" :cases ((eq bank :kc) (equal half 0))
           :use (:instance s260-indexed-plane-is-in-its-cache-half
                    (n 16) (unit (s260-kv-memory-unit bank)))
           :in-theory (e/d (s260-cache-planes s260-kv-memory-unit bitp)
                           (s260-list-planes s260-plane-path)))))

(defthmd stories260k-rtl-the-cache-half-selector-advances-to-the-next-released-sample
  (b* (((mv next before &) (s260-instrumented-rise prior pins fixed))
       (after (mv-nth 1 (s260-instrumented-rise next (list 1 rx) fixed)))
       (select (s260-kv-half-select bank))
       (enable (s260-core-pin (s260-cache-read-enable-pin bank) before))
       (address (s260-core-pin (s260-cache-read-address-pin bank) before)))
    (implies (and (member-equal bank '(:kc :vc)) (4vec-p (car pins)) (4vec-p (cadr pins))
                  (bitp enable))
             (equal (s260-core-pin select after)
                    (if (equal enable 1) (4vec-part-select 14 1 address)
                      (s260-core-pin select before)))))
  :hints (("Goal" :cases ((eq bank :kc))
           :use
            (stories260k-rtl-cache-memory-and-operand-register-samples-carry-across-the-clock
             stories260k-rtl-the-cache-selector-captures-the-fetch-half-and-holds-without-a-fetch
             (:instance s260-equal-measured-port-vectors-agree-on-each-member
              (paths (s260-cache-issue-carried-contacts))
              (path (cons "core" (s260-kv-half-select bank)))
              (a (mv-nth 1 (s260-instrumented-rise
                             (mv-nth 0 (s260-instrumented-rise prior pins fixed)) (list 1 rx) fixed)))
              (b (mv-nth 2 (s260-instrumented-rise prior pins fixed)))))
           :in-theory (union-theories
             '(s260-core-pin s260-kv-half-select member-equal eq (:e s260-cache-issue-carried-contacts)
               (:e member-equal) (:e consp) (:e car) (:e cdr) (:e equal))
             (theory 'minimal-theory)))))

(defthmd stories260k-rtl-configured-cache-plane-state-advances-to-the-next-released-sample
  (b* ((fixed (s260-source-configuration))
       ((mv next before &) (s260-instrumented-rise prior pins fixed))
       (after (mv-nth 1 (s260-instrumented-rise next (list 1 rx) fixed)))
       ((list we re wa ra di q mem) (s260-expected-cache-plane-inputs prefix before)))
    (implies (and (member-equal prefix (s260-cache-planes))
                  (4vec-p (car pins)) (4vec-p (cadr pins))
                  (s260-plane-bank-controls-in-range prefix before) (unsigned-byte-p 14 idx))
             (and (equal (4vec-part-select idx 1 (s260-pin (append prefix "ram_MEM") after))
                         (if (and (equal we 1) (equal idx wa)) (4vec-part-select 0 1 di)
                           (4vec-part-select idx 1 mem)))
                  (equal (4vec-part-select 0 1 (s260-pin (append prefix "DO") after))
                         (if (equal re 1) (4vec-part-select ra 1 mem)
                           (4vec-part-select 0 1 q))))))
  :hints (("Goal" :use
            (s260-cache-plane-data-outputs-frame-the-local-word-and-read-the-old-bit
             (:instance s260-each-cache-plane-ram-and-output-carry-to-the-next-released-sample
              (fixed (s260-source-configuration))))
           :in-theory (theory 'minimal-theory))))
