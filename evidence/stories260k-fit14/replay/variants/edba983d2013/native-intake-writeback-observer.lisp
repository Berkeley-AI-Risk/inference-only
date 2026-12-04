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
(include-book "native-scratch-packed-numeric" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

; Every fitted result contact is one bit wide. This permits the known bus
; projection to refine the observer's four-state sampling at any store width.
(local
 (defund s14-writeback-result-contact-width-check (i)
   (let* ((wire (m5d-kv-contact-bit "result" i))
          (form (m5d-kv-pre-pin wire)))
     (and (svex-lookup wire (cadr (s14-machine-tables)))
          (equal (svex-rewrite-top (s14-public-limit-term 1 form)) form)))))

(local
 (defun s14-writeback-result-contact-width-checks (n)
   (if (zp n) t
     (and (s14-writeback-result-contact-width-check (1- n))
          (s14-writeback-result-contact-width-checks (1- n))))))

(assert-event (s14-writeback-result-contact-width-checks 64))

(local
 (defthmd s14-writeback-result-contact-width-check-at-index
   (implies (and (natp i) (natp n) (< i n)
                 (s14-writeback-result-contact-width-checks n))
     (s14-writeback-result-contact-width-check i))
   :hints (("Goal" :induct (s14-writeback-result-contact-width-checks n)
     :in-theory (enable s14-writeback-result-contact-width-checks)))))

(local
 (defthmd s14-writeback-result-limit-is-one-bit
   (equal (svex-eval (s14-public-limit-term 1 term) env)
          (4vec-concat 1 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval
     svexlist-eval svex-apply)))))

(local
 (defthmd s14-writeback-result-contact-is-one-bit-wide
   (let* ((wire (m5d-kv-contact-bit "result" i))
          (raw (svex-env-lookup wire (s14-public-native-pre prior 1 rx))))
     (implies (and (natp i) (< i 64))
       (equal (4vec-concat 1 raw 0) raw)))
   :hints (("Goal" :use ((:instance s14-writeback-result-contact-width-check-at-index (n 64))
          (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock
            (name (m5d-kv-contact-bit "result" i)))
          (:instance s14-writeback-result-limit-is-one-bit
            (term (m5d-kv-pre-pin (m5d-kv-contact-bit "result" i)))
            (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-writeback-result-contact-width-check
       (:e s14-writeback-result-contact-width-checks) (:e natp) m5d-kv-probe-bit
       svex-rewrite-top-correct s14-public-native-pre s14-native-observed-rise
       s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
       car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-writeback-result-low-width-is-idempotent
   (implies (natp n)
     (equal (4vec-concat n (s14-native-store-result-projection n snap) 0)
            (s14-native-store-result-projection n snap)))
   :hints (("Goal" :use ((:instance
      s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
      (w n) (snapshot snap)))
     :in-theory (theory 'minimal-theory)))))

(local
 (defthmd s14-writeback-observed-result-packs-an-appended-bit
   (implies (and (natp (s14-probe-word wires snap)) (bitp (s14-probe-bit name snap)))
     (equal (s14-probe-word (append wires (list name)) snap)
            (+ (s14-probe-word wires snap) (* (expt 2 (len wires)) (s14-probe-bit name snap)))))
   :hints (("Goal" :induct (len wires)
     :in-theory (e/d (s14-probe-word len expt natp bitp) (s14-probe-bit))))))

(local
 (defthm s14-writeback-result-contact-count
   (equal (len (s14-scratch-address-names "result" n)) (nfix n))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names) (m5d-kv-contact-bit))))))

(local
 (defthmd s14-writeback-preedge-is-a-native-environment
   (svex-env-p (s14-public-native-pre prior 1 rx))
   :hints (("Goal"
     :use ((:instance s14-native-half-returns-environments (rst 1) (level 0) (postp nil)))
     :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
       s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
       car-cons cdr-cons) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm s14-writeback-result-contact-name-is-a-string
   (stringp (m5d-kv-contact-bit "result" i))
   :hints (("Goal" :in-theory (enable m5d-kv-contact-bit m5d-kv-contact-path)))))

(defthmd s14-writeback-observed-word-is-the-known-bus-projection
   (let* ((snap (s14-public-native-pre prior 1 rx))
          (word (s14-native-store-result-projection n snap)))
     (implies (and (natp n) (<= n 64) (natp word))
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
     :use (s14-writeback-preedge-is-a-native-environment
           (:instance s14-writeback-result-contact-is-one-bit-wide (i (1- n)))
           (:instance s14-writeback-result-low-width-is-idempotent
             (n (1- n)) (snap (s14-public-native-pre prior 1 rx)))
           (:instance s14-scratch-binary-packing-has-a-known-prefix-and-high-bit
             (n (1- n))
             (low (s14-native-store-result-projection (1- n) (s14-public-native-pre prior 1 rx)))
             (high (svex-env-lookup (m5d-kv-contact-bit "result" (1- n))
                       (s14-public-native-pre prior 1 rx))))
           (:instance s14-reset-contact-is-real-probe-when-known
             (wire (m5d-kv-contact-bit "result" (1- n))) (snapshot (s14-public-native-pre prior 1 rx)))
           (:instance s14-writeback-observed-result-packs-an-appended-bit
             (wires (s14-scratch-address-names "result" (1- n)))
             (name (m5d-kv-contact-bit "result" (1- n))) (snap (s14-public-native-pre prior 1 rx))))
     :in-theory (e/d (s14-reset-contact logapp bitops::ash-is-expt-*-x)
       (m5d-kv-contact-bit s14-probe-word s14-probe-bit 4vec-concat svex-env-lookup s14-public-native-pre
        s14-scratch-address-names s14-native-store-result-projection))
     :do-not '(generalize eliminate-destructors) :do-not-induct t)))

(defthmd s14-writeback-low-slice-is-the-original-word-at-its-physical-width
  (let ((pre (s14-public-native-pre prior 1 rx)))
    (implies (and (natp n) (<= n 64) (integerp value)
                  (equal (s14-native-store-result-projection 64 pre) (loghead 64 value)))
      (and (equal (s14-native-store-result-projection n pre) (loghead n value))
           (equal (s14-probe-word (s14-scratch-address-names "result" n) pre)
                  (loghead n value)))))
  :hints (("Goal"
    :use (s14-writeback-observed-word-is-the-known-bus-projection
          (:instance s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
            (w n) (n 64) (snapshot (s14-public-native-pre prior 1 rx))))
    :in-theory (e/d (4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val)
                   (s14-probe-word s14-native-store-result-projection s14-public-native-pre))
    :do-not '(preprocess) :do-not-induct t)))
