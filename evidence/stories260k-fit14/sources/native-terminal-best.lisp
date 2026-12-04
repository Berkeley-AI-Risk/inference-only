(in-package "SV")
(include-book "native-public-preedge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reset-contact-bridge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-addresses" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-word-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-write-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

; The catalog's :best destination receives the low 48 bits of the
; physical 64-bit result bus. Its lane is signed.
(local
 (defthmd s14-best-observer-catalog-uses-48-signed-result-contacts
   (let ((lane (nth 7 acl2::*s14-native-event-lanes*)))
     (and (equal (nth 7 lane) (s14-scratch-address-names "result" 48))
          (equal (len (nth 7 lane)) 48)
          (equal (nth 8 lane) 1)))
   :hints (("Goal" :in-theory (union-theories
     '((:e s14-scratch-address-names) (:e nth) (:e len) (:e equal))
     (theory 'minimal-theory))))))

(local
 (defund s14-best-result-contact-width-check (i)
   (let* ((wire (m5d-kv-contact-bit "result" i))
          (form (m5d-kv-pre-pin wire)))
     (and (svex-lookup wire (cadr (s14-machine-tables)))
          (equal (svex-rewrite-top (s14-public-limit-term 1 form)) form)))))

(local
 (defun s14-best-result-contact-width-checks (n)
   (if (zp n) t
     (and (s14-best-result-contact-width-check (1- n))
          (s14-best-result-contact-width-checks (1- n))))))

(assert-event (s14-best-result-contact-width-checks 48))

(local
 (defthmd s14-best-result-contact-width-check-at-index
   (implies (and (natp i) (natp n) (< i n)
                 (s14-best-result-contact-width-checks n))
     (s14-best-result-contact-width-check i))
   :hints (("Goal" :induct (s14-best-result-contact-width-checks n)
     :in-theory (enable s14-best-result-contact-width-checks)))))

(local
 (defthmd s14-best-result-limit-is-one-bit
   (equal (svex-eval (s14-public-limit-term 1 term) env)
          (4vec-concat 1 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval
     svexlist-eval svex-apply)))))

(local
 (defthmd s14-best-result-contact-is-one-bit-wide
   (let* ((wire (m5d-kv-contact-bit "result" i))
          (raw (svex-env-lookup wire (s14-public-native-pre prior 1 rx))))
     (implies (and (natp i) (< i 48))
       (equal (4vec-concat 1 raw 0) raw)))
   :hints (("Goal" :use ((:instance s14-best-result-contact-width-check-at-index (n 48))
          (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock
            (name (m5d-kv-contact-bit "result" i)))
          (:instance s14-best-result-limit-is-one-bit
            (term (m5d-kv-pre-pin (m5d-kv-contact-bit "result" i)))
            (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-best-result-contact-width-check
       (:e s14-best-result-contact-width-checks) (:e natp) m5d-kv-probe-bit
       svex-rewrite-top-correct s14-public-native-pre s14-native-observed-rise
       s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
       car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-best-natural-slice-is-a-loghead
   (implies (and (natp n) (integerp word))
     (equal (4vec-concat n word 0) (loghead n word)))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec 2vec 2vec-p 2vec->val
      4vec->upper 4vec->lower)
     :do-not-induct t))))

(local
 (defthmd s14-best-natural-shift-is-a-logtail
   (implies (and (natp n) (natp word))
     (and (equal (4vec-rsh n word) (logtail n word))
          (natp (logtail n word))))
   :hints (("Goal" :in-theory (enable 4vec-rsh 4vec-shift-core 2vec 2vec-p
       2vec->val 4vec->upper 4vec->lower acl2::right-shift-to-logtail)
     :do-not-induct t))))

(local
 (defthmd s14-best-zero-shift-is-identity
   (implies (4vec-p word)
     (equal (4vec-rsh 0 word) word))
   :hints (("Goal" :in-theory (enable 4vec-rsh 4vec-shift-core 2vec 2vec-p
       2vec->val 4vec 4vec->upper 4vec->lower)
     :do-not-induct t))))

(local
 (defthmd s14-best-numeric-concat-packs-the-two-fields
   (implies (and (natp n) (natp low) (equal (loghead n low) low) (bitp high))
     (equal (4vec-concat n low high) (+ low (* (expt 2 n) high))))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower
     2vec-p 2vec->val logapp bitops::ash-is-expt-*-x)
     :do-not-induct t))))

(local
 (defthmd s14-known-best-word-has-a-numeric-low-word-and-a-high-bit
   (let ((word (4vec-concat n low (4vec-concat 1 high 0))))
     (implies (and (natp n) (4vec-p low) (4vec-p high)
                   (equal (4vec-concat n low 0) low)
                   (equal (4vec-concat 1 high 0) high)
                   (natp word))
       (and (natp low) (bitp high) (equal word (+ low (* (expt 2 n) high))))))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative (w1 n) (w2 n) (a low) (b high) (c 0))
           (:instance 4vec-rsh-of-concat (sh n) (w n) (x low) (y high))
           (:instance s14-best-natural-slice-is-a-loghead (word (4vec-concat n low high)))
           (:instance s14-best-natural-shift-is-a-logtail (word (4vec-concat n low high)))
           (:instance s14-best-natural-slice-is-a-loghead (n 1) (word high))
           (:instance s14-best-natural-slice-is-a-loghead (word low))
           (:instance s14-best-numeric-concat-packs-the-two-fields))
     :in-theory (union-theories
       '(s14-best-zero-shift-is-identity (:type-prescription acl2::loghead-type)
         (:type-prescription acl2::bitp-loghead-1)
         (:e natp) (:e <) (:e binary-+) (:e unary--) (:e 4vec)
         acl2::inverse-of-+
         (:e bitp) natp bitp 2vec-p 2vec->val 2vec 4vec->upper 4vec->lower)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-best-result-low-width-is-idempotent
   (implies (natp n)
     (equal (4vec-concat n (s14-native-store-result-projection n snap) 0)
            (s14-native-store-result-projection n snap)))
   :hints (("Goal" :use ((:instance
      s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
      (w n) (snapshot snap)))
     :in-theory (theory 'minimal-theory)))))

(local
 (defthmd s14-best-observed-result-packs-an-appended-bit
   (implies (and (natp (s14-probe-word wires snap)) (bitp (s14-probe-bit name snap)))
     (equal (s14-probe-word (append wires (list name)) snap)
            (+ (s14-probe-word wires snap) (* (expt 2 (len wires)) (s14-probe-bit name snap)))))
   :hints (("Goal" :induct (len wires)
     :in-theory (e/d (s14-probe-word len expt natp bitp) (s14-probe-bit))))))

(local
 (defthm s14-best-result-contact-count
   (equal (len (s14-scratch-address-names "result" n)) (nfix n))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names) (m5d-kv-contact-bit))))))

(local
 (defthmd s14-best-preedge-is-a-native-environment
   (svex-env-p (s14-public-native-pre prior 1 rx))
   :hints (("Goal"
     :use ((:instance s14-native-half-returns-environments (rst 1) (level 0) (postp nil)))
     :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
       s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
       car-cons cdr-cons) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm s14-best-result-contact-name-is-a-string
   (stringp (m5d-kv-contact-bit "result" i))
   :hints (("Goal" :in-theory (enable m5d-kv-contact-bit m5d-kv-contact-path)))))

(local
 (defthmd s14-best-observed-word-is-the-known-bus-projection
   (let* ((snap (s14-public-native-pre prior 1 rx))
          (word (s14-native-store-result-projection n snap)))
     (implies (and (natp n) (<= n 48) (natp word))
       (equal (s14-probe-word (s14-scratch-address-names "result" n) snap) word)))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names)
       (s14-probe-word s14-probe-bit 4vec-concat svex-env-lookup s14-public-native-pre
        s14-native-store-result-projection m5d-kv-contact-bit)))
    ("Subgoal *1/1" :expand ((s14-probe-word nil (s14-public-native-pre prior 1 rx))
                            (s14-native-store-result-projection n (s14-public-native-pre prior 1 rx))))
    ("Subgoal *1/2"
     :expand ((s14-scratch-address-names "result" n)
              (s14-native-store-result-projection n (s14-public-native-pre prior 1 rx)))
     :use (s14-best-preedge-is-a-native-environment
           (:instance s14-best-result-contact-is-one-bit-wide (i (1- n)))
           (:instance s14-best-result-low-width-is-idempotent
             (n (1- n)) (snap (s14-public-native-pre prior 1 rx)))
           (:instance s14-known-best-word-has-a-numeric-low-word-and-a-high-bit
             (n (1- n))
             (low (s14-native-store-result-projection (1- n) (s14-public-native-pre prior 1 rx)))
             (high (svex-env-lookup (m5d-kv-contact-bit "result" (1- n))
                       (s14-public-native-pre prior 1 rx))))
           (:instance s14-reset-contact-is-real-probe-when-known
             (wire (m5d-kv-contact-bit "result" (1- n))) (snapshot (s14-public-native-pre prior 1 rx)))
           (:instance s14-best-observed-result-packs-an-appended-bit
             (wires (s14-scratch-address-names "result" (1- n)))
             (name (m5d-kv-contact-bit "result" (1- n))) (snap (s14-public-native-pre prior 1 rx))))
     :in-theory (e/d (s14-reset-contact)
       (m5d-kv-contact-bit s14-probe-word s14-probe-bit 4vec-concat svex-env-lookup s14-public-native-pre
        s14-scratch-address-names s14-native-store-result-projection))
     :do-not '(generalize eliminate-destructors) :do-not-induct t))))

(local
 (defthmd s14-best-64-bit-result-converts-to-the-original-signed-48-bit-value
   (implies (signed-byte-p 48 value)
     (and (natp (4vec-concat 48 (loghead 64 value) 0))
          (equal (logext 48 (4vec-concat 48 (loghead 64 value) 0)) value)))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower
       2vec-p 2vec->val)
     :do-not-induct t))))

(defthmd s14-known-64-bit-writeback-supplies-the-exact-signed-best-observation
  (let ((pre (s14-public-native-pre prior 1 rx)))
    (implies (and (signed-byte-p 48 value)
                  (equal (s14-native-store-result-projection 64 pre) (loghead 64 value)))
      (equal (s14-lane-word (nth 7 acl2::*s14-native-event-lanes*) t pre) value)))
  :hints (("Goal"
    :use (s14-best-observer-catalog-uses-48-signed-result-contacts
          s14-best-64-bit-result-converts-to-the-original-signed-48-bit-value
          (:instance s14-best-observed-word-is-the-known-bus-projection (n 48))
          (:instance s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
             (w 48) (n 64) (snapshot (s14-public-native-pre prior 1 rx))))
    :in-theory (union-theories '(s14-lane-word
      (:e nth) (:e natp) (:e equal) (:e len))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
