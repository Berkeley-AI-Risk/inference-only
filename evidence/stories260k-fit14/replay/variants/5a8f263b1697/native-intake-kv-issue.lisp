; Rebuild the V2 cache argument using the clocked fetch address and held Q.
(in-package "SV")

(include-book "native-intake-kv" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-read-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-public-preedge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "snapshot-sampled-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defund s14-intake-kv-lane-index (v bank)
  (+ (if v 25 23) bank))

(defund s14-intake-kv-age-zero-row-p (v prior rx0 history start rom)
  (let* ((bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))))
         (role (s14-intake-kv-role v))
         (argument (s14-intake-kv-original-argument history start rom)))
    (equal (assoc-eq role (s14-intake-ordered-rows (s14-intake-kv-pc v) prior rx0))
           (list role (s14-intake-kv-lane-index v bank) (car argument) (cadr argument)))))

(defthmd s14-intake-kv-exact-observer-row-and-response-satisfy-the-intake-argument
  (b* ((pc (s14-intake-kv-pc v))
       (role (s14-intake-kv-role v))
       (middle (s14-public-native-high prior 1 rx0))
       (argument (s14-intake-kv-original-argument history start rom)))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                  (s14-intake-kv-age-zero-row-p v prior rx0 history start rom))
      (s14-intake-argument-p role argument
                             (s14-intake-ordered-rows pc prior rx0)
                             (s14-intake-ordered-rows pc middle rx1)
                             prior rx0 rx1 rx2)))
  :hints (("Goal"
           :cases ((equal v t))
           :use (s14-intake-kv-original-word-discharges-the-packed-source-handoff)
           :in-theory (union-theories '(s14-intake-kv-age-zero-row-p s14-intake-argument-p s14-intake-kv-role
                                        s14-intake-ordinarily-signed-role-p
                                        (:e member-equal) (:e s14-role-name) (:e equal)
                                        car-cons cdr-cons nth (:e nth) (:e zp) (:e binary-+) (:e symbolp))
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(local
 (defthmd s14-intake-kv-address-history-finds-the-first-fitted-row
   (implies (and bank (assoc-equal bank reads))
     (equal (assoc-equal bank (append (s14-address-history reads) rest))
            (take 3 (assoc-equal bank reads))))
   :hints (("Goal" :induct (s14-address-history reads)
            :in-theory (enable s14-address-history take acl2::take-of-len-free)))))

(local
 (defthmd s14-intake-kv-issue-rebuilds-the-cache-argument-from-its-row
   (b* ((pc (s14-intake-kv-pc v))
        (role (s14-intake-kv-role v))
        (lane (s14-kv-observer-row v bank)))
     (implies (and (booleanp v) (bitp bank)
                   (equal (assoc-eq role (cadr ghost))
                          (list role (s14-intake-kv-lane-index v bank) address)))
       (equal (nth 2 (s14-observed-issue-args (cadr (nth pc *s14-native-observer-roles*))
                                             (cadr ghost) (s14-control-sample :i pre) pre))
              (list address (s14-lane-word lane nil pre)))))
   :hints (("Goal" :cases ((equal v t) (equal bank 0))
            :in-theory (union-theories '(s14-intake-kv-pc s14-intake-kv-role
                                         s14-intake-kv-lane-index s14-observed-issue-args
                                         s14-role-name booleanp bitp nth endp
                                         (:e nth) (:e s14-kv-observer-row) (:e equal)
                                         (:e binary-+) (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-intake-kv-pre-edge-is-an-environment
   (svex-env-p (s14-public-native-pre prior rst rx))
   :hints (("Goal" :use ((:instance s14-native-half-returns-environments (level 0) (postp nil)))
            :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
                                         s14-half-clock-has-pair-shape mv-nth (:e mv-nth)
                                         (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(local (defthmd s14-intake-kv-string-probe-encodes-its-raw-lookup
 (implies (and (svex-env-p env) (stringp wire))
    (equal (s14-snapshot-observation-bit (s14-probe-bit wire env))
           (s14-snapshot-observation-bit (svex-env-lookup wire env))))
 :hints (("Goal" :cases ((hons-assoc-equal wire env)) :in-theory (enable s14-probe-bit s14-snapshot-observation-bit
                             hons-get svex-env-lookup svar-fix bitp)))))
(local (defthmd s14-intake-kv-single-fitted-digit-is-the-observed-bit
 (implies (and (stringp wire) (svex-lookup wire (cadr (s14-machine-tables))))
  (equal (svex-eval (s14-snapshot-code-bit (s14-public-pre-contact wire)) (s14-public-native-base rst rx prior))
         (s14-snapshot-observation-bit (s14-probe-bit wire (s14-public-native-pre prior rst rx)))))
 :hints (("Goal" :use (s14-intake-kv-pre-edge-is-an-environment
     s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
     (:instance s14-intake-kv-string-probe-encodes-its-raw-lookup (env (s14-public-native-pre prior rst rx))))
   :in-theory (union-theories '(s14-snapshot-code-bit-reflects-knownness) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-intake-kv-word-expression (wires)
 (if (endp wires) 0 (svex-call 'concat (list 1 (s14-snapshot-code-bit (s14-public-pre-contact (car wires))) (s14-intake-kv-word-expression (cdr wires))))))
(defun s14-intake-kv-word-contacts-listed (wires)
 (if (endp wires) t (and (stringp (car wires)) (svex-lookup (car wires) (cadr (s14-machine-tables)))
           (s14-intake-kv-word-contacts-listed (cdr wires)))))
(local (defthmd s14-intake-kv-three-arguments-concatenate
 (equal (svex-eval (svex-call 'concat (list 1 a b)) env) (4vec-concat 1 (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))
(local (defthmd s14-intake-kv-classify-one-bit-and-known-higher-digits
 (implies (4vec-p high)
  (equal (s14-snapshot-classify-strobes (4vec-concat 1 (s14-snapshot-observation-bit low) high))
     (if (and (bitp low) (natp (s14-snapshot-classify-strobes high))) (+ low (* 2 (s14-snapshot-classify-strobes high)))
       :unobserved)))
 :hints (("Goal" :cases ((equal low 0) (equal low 1))
   :in-theory (enable s14-snapshot-classify-strobes s14-snapshot-observation-bit bitp
                      bitops::ash-is-expt-*-x logapp acl2::expt2 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 4vec-p 2vec natp)))))
(local (defthmd s14-intake-kv-compiled-contacts-preserve-every-observer-digit
 (implies (s14-intake-kv-word-contacts-listed wires)
    (equal (s14-snapshot-classify-strobes (svex-eval (s14-intake-kv-word-expression wires) (s14-public-native-base rst rx prior)))
           (s14-probe-word wires (s14-public-native-pre prior rst rx))))
 :hints (("Goal" :induct (s14-intake-kv-word-expression wires)
    :in-theory (union-theories '(s14-intake-kv-word-expression s14-intake-kv-word-contacts-listed s14-intake-kv-three-arguments-concatenate
      s14-intake-kv-classify-one-bit-and-known-higher-digits s14-intake-kv-single-fitted-digit-is-the-observed-bit
      return-type-of-svex-eval.val s14-probe-word svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
      (:e s14-snapshot-classify-strobes) (:e natp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local
 (defun s14-intake-kv-lane-input (v bank)
   (s14-arithmetic-source-word (nth (if (equal bank 0) 1 2) (s14-intake-kv-fields v)))))

(local
 (defun s14-intake-kv-pre-lane-proof (v bank lemma)
   (declare (xargs :mode :program))
   (b* ((wires (nth 6 (s14-kv-observer-row v bank)))
        (source (s14-intake-kv-lane-input v bank))
        (observer (s14-intake-kv-word-expression wires))
        (guard (s14-arithmetic-known-word source))
        (checked (s14-arithmetic-select guard observer source))
        (proof (s14-public-proof-for-difference (s14-public-bit-difference checked source) nil)))
     `(progn
        (assert-event (and (equal (len ',wires) 16)
                           (equal (nth 8 (s14-kv-observer-row ,v ,bank)) 1)
                           (s14-intake-kv-word-contacts-listed ',wires)))
        (defthmd ,lemma
          (let* ((env (s14-public-native-base 1 rx prior))
                 (raw (svex-eval (s14-intake-kv-lane-input ,v ,bank) env)))
            (implies (natp raw)
              (equal (s14-lane-word (s14-kv-observer-row ,v ,bank) nil
                                    (s14-public-native-pre prior 1 rx))
                     (logext 16 raw))))
          :hints (("Goal"
                   :use ((:instance s14-public-verified-outputs-agree
                                    (lhs ',checked) (rhs ',source) (masks nil) (proof ',proof)
                                    (env (s14-public-native-base 1 rx prior)))
                         (:instance s14-arithmetic-eval-case-select
                                    (guard ',guard) (set ',observer) (unset ',source)
                                    (env (s14-public-native-base 1 rx prior)))
                         (:instance s14-arithmetic-eval-known-word
                                    (term ',source) (env (s14-public-native-base 1 rx prior)))
                         (:instance svex-env-check-boolmasks-correct
                                    (boolmasks nil) (env (s14-public-native-base 1 rx prior)))
                         (:instance s14-intake-kv-compiled-contacts-preserve-every-observer-digit
                                    (wires ',wires) (rst 1)))
                   :in-theory (union-theories
                               '(s14-lane-word s14-snapshot-classify-strobes
                                 svex-env-check-boolmasks natp bitp (:e bitp)
                                 (:e s14-arithmetic-known-word) (:e s14-arithmetic-select)
                                 (:e s14-intake-kv-lane-input) (:e s14-kv-observer-row)
                                 (:e s14-intake-kv-word-contacts-listed) (:e s14-intake-kv-word-expression)
                                 (:e s14-public-bit-difference) (:e svar-boolmasks-p)
                                 (:e s14-snapshot-verified-proof) (:e len) (:e nth)
                                 (:e integerp) (:e equal) (:e car) (:e cdr))
                               (theory 'minimal-theory))
                   :do-not '(preprocess) :do-not-induct t)))))))

(local (make-event (value (s14-intake-kv-pre-lane-proof nil 0 's14-intake-k0-issue-lane-reads-the-delayed-port))))
(local (make-event (value (s14-intake-kv-pre-lane-proof nil 1 's14-intake-k1-issue-lane-reads-the-delayed-port))))
(local (make-event (value (s14-intake-kv-pre-lane-proof t 0 's14-intake-v0-issue-lane-reads-the-delayed-port))))
(local (make-event (value (s14-intake-kv-pre-lane-proof t 1 's14-intake-v1-issue-lane-reads-the-delayed-port))))

(local
 (defthmd s14-intake-kv-issue-observer-reads-the-signed-held-word
   (let ((raw (m5d-rkv-register-word v bank 16 prior)))
     (implies (and (booleanp v) (bitp bank) (natp raw))
       (equal (s14-lane-word (s14-kv-observer-row v bank) nil
                             (s14-public-native-pre prior 1 rx))
              (logext 16 raw))))
   :hints (("Goal" :cases ((equal v t) (equal bank 0))
            :use (s14-intake-kv-source-contacts-read-the-delayed-selector-and-words)
            :in-theory (union-theories '(s14-intake-kv-lane-input s14-intake-kv-fields
                                         s14-intake-k0-issue-lane-reads-the-delayed-port
                                         s14-intake-k1-issue-lane-reads-the-delayed-port
                                         s14-intake-v0-issue-lane-reads-the-delayed-port
                                         s14-intake-v1-issue-lane-reads-the-delayed-port
                                         booleanp bitp (:e equal) (:e nth))
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-intake-kv-address-triple-from-the-row
   (implies (equal row (list kind lane address value))
     (equal (take 3 row) (list kind lane address)))
   :hints (("Goal" :in-theory (enable take)))))

(defthmd s14-intake-kv-v2-issue-reconstructs-the-original-cache-argument-from-the-fitted-row
  (b* ((pc (s14-intake-kv-pc v))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (ghost (list owner (s14-intake-history-addresses pc prior rx0 rx1)))
       (argument (s14-intake-kv-original-argument history start rom)))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                  (s14-intake-kv-age-zero-row-p v prior rx0 history start rom))
      (equal (nth 2 (s14-observed-issue-args (cadr (nth pc *s14-native-observer-roles*))
                                             (cadr ghost) (s14-control-sample :i (s14-public-native-pre issue 1 rx2))
                                             (s14-public-native-pre issue 1 rx2)))
             (list (car argument) (cadr argument)))))
  :hints (("Goal"
           :use (s14-intake-kv-original-word-captures-at-age-zero-and-holds-at-age-one
                 (:instance s14-intake-kv-address-history-finds-the-first-fitted-row
                            (bank (s14-intake-kv-role v))
                            (reads (s14-intake-ordered-rows (s14-intake-kv-pc v) prior rx0))
                            (rest (s14-address-history
                                   (s14-intake-ordered-rows (s14-intake-kv-pc v)
                                     (s14-public-native-high prior 1 rx0) rx1))))
                 (:instance s14-intake-kv-address-triple-from-the-row
                            (row (assoc-eq (s14-intake-kv-role v)
                                  (s14-intake-ordered-rows (s14-intake-kv-pc v) prior rx0)))
                            (kind (s14-intake-kv-role v))
                            (lane (s14-intake-kv-lane-index v (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))))
                            (address (car (s14-intake-kv-original-argument history start rom)))
                            (value (cadr (s14-intake-kv-original-argument history start rom))))
                 (:instance s14-intake-kv-issue-rebuilds-the-cache-argument-from-its-row
                            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))))
                            (address (car (s14-intake-kv-original-argument history start rom)))
                            (ghost (list owner (s14-intake-history-addresses (s14-intake-kv-pc v) prior rx0 rx1)))
                            (pre (s14-public-native-pre (s14-intake-age-two-state prior rx0 rx1) 1 rx2)))
                 (:instance s14-intake-kv-issue-observer-reads-the-signed-held-word
                            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))))
                            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
                 (:instance s14-intake-kv-signed-value-from-raw16
                            (raw (m5d-rkv-register-word v (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))) 16
                                   (s14-intake-age-two-state prior rx0 rx1)))
                            (value (cadr (s14-intake-kv-original-argument history start rom))))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::size1 16) (bitops::size 16)
                            (bitops::i (cadr (s14-intake-kv-original-argument history start rom)))))
           :in-theory (union-theories '(s14-intake-kv-age-zero-row-p s14-intake-kv-prefix-p
                                        s14-intake-kv-clock-p s14-intake-history-addresses
                                        s14-intake-kv-role m5d-rkv-bank bitops::cancel-loghead-under-logext
                                        acl2::logext-identity natp unsigned-byte-p integer-range-p
                                        (:t loghead) (:e bitp) (:e equal)
                                        (:e posp) (:e nfix) (:e binary-+) (:e <)
                                        take acl2::take-of-cons car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))
