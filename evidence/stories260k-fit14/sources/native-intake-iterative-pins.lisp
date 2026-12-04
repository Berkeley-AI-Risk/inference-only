(in-package "SV")

(include-book "native-intake-iterative-contacts" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-writeback-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-rotary-ready" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s14-intake-iterative-roles-are-the-approved-opcodes
  (implies (member-equal pc (append *s14-root-sites* *s14-div-sites*))
           (and (natp pc) (< pc 104)
                (equal (car (nth pc *s14-native-observer-roles*))
                       (if (s14-iterative-root-site-p pc) :isqrt :div))
                (equal (car (nth pc *s14-pc-insns*))
                       (if (s14-iterative-root-site-p pc) :isqrt :div))))
  :hints (("Goal" :in-theory
           (union-theories '(s14-iterative-root-site-p member-equal (:e nth) (:e natp) (:e <)
                             (:e binary-append) (:e equal) (:e endp) (:e car) car-cons cdr-cons)
                           (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s14-intake-iterative-selected-expressions-encode-actual-source-fields
  (let* ((payload (s14-fast-age-two-payload env))
         (values (s14-fast-role-values (cadr (nth pc *s14-native-observer-roles*)) payload)))
    (implies (member-equal pc (append *s14-root-sites* *s14-div-sites*))
             (and (equal (svex-eval (s14-fitted-selected-source-expression pc 9) env)
                         (loghead 64 (nth 0 values)))
                  (implies (member-equal pc *s14-div-sites*)
                           (equal (svex-eval (s14-fitted-selected-source-expression pc 10) env)
                                  (loghead 64 (nth 1 values)))))))
  :hints (("Goal"
           :use (s14-intake-iterative-roles-are-the-approved-opcodes
                 (:instance s14-fast-age-two-payload-has-the-declared-width)
                 (:instance s14-every-physical-issue-payload-refines-the-routed-operands
                            (payload (s14-fast-age-two-payload env)))
                 (:instance s14-fitted-source-expressions-evaluate-the-routed-data (group 9))
                 (:instance s14-fitted-source-expressions-evaluate-the-routed-data (group 10)))
           :in-theory (union-theories '(s14-native-site-payload-refines s14-physical-issued-payload-ok
                                       s14-physical-issue-source-domain s14-probe-arity
                                       s14-iterative-root-site-p
                                       (:e <) (:e equal) (:e member-eq) (:e len) (:e nth)
                                       (:e natp) (:e car) (:e cdr)
                                       member-equal (:e binary-append) (:e endp)
                                       car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s14-intake-iterative-request-widths
  (and (implies (unsigned-byte-p 45 x) (equal (loghead 64 x) x))
       (unsigned-byte-p 64 (loghead 64 x))
       (implies (signed-byte-p 64 x) (equal (logext 64 (loghead 64 x)) x))
       (implies (unsigned-byte-p 64 x) (equal (loghead 64 x) x)))
  :hints (("Goal"
           :use ((:instance bitops::unsigned-byte-p-incr (bitops::a 45) (bitops::b 64) (bitops::x x))
                 (:instance bitops::cancel-loghead-under-logext (bitops::m 64) (bitops::n 64) (bitops::x x))
                 (:instance bitops::unsigned-byte-p-of-loghead (bitops::size 64)
                            (bitops::size1 64) (bitops::i x)))
           :in-theory (e/d (acl2::loghead-identity acl2::logext-identity unsigned-byte-p
                            integer-range-p)
                           (loghead logext signed-byte-p))
           :do-not-induct t))))

(local (defthmd s14-intake-iterative-first-two-positions
  (and (equal (nth 0 xs) (car xs)) (equal (nth 1 xs) (cadr xs)))
  :hints (("Goal" :expand ((nth 1 xs) (nth 0 xs) (nth 0 (cdr xs)))))))

(local (defthmd s14-intake-iterative-project-argument-vector
  (implies (equal fields (s14-intake-argument-values args))
           (and (equal (loghead 64 (nth 0 fields)) (loghead 64 (cadar args)))
                (equal (loghead 64 (nth 1 fields)) (loghead 64 (cadadr args)))))
  :hints (("Goal"
           :use ((:instance s14-intake-argument-value-at-position (n 0))
                 (:instance s14-intake-argument-value-at-position (n 1))
                 (:instance s14-intake-iterative-first-two-positions (xs args)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s14-intake-iterative-signed-lane-recovers-the-original-value
  (implies (and (equal fitted selected) (equal selected encoded)
                (equal encoded (loghead 64 original))
                (signed-byte-p 64 original))
           (equal (logext 64 fitted) original))
  :hints (("Goal" :in-theory (union-theories '(s14-intake-iterative-request-widths)
                                            (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-intake-twenty-iterative-sites-supply-the-reached-writeback-operand-premise
  (let* ((rootp (s14-iterative-root-site-p pc))
         (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
         (args (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape))
         (issue (s14-intake-age-two-state prior rx0 rx1))
         (env (s14-public-native-base 1 rx2 issue))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (if rootp 0 (svex-eval (s14-iterative-request-denominator) env))))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (equal (s14-scratch-base-register-word (car (s14-iterative-writeback-fields rootp)) issue) 0)
                  (equal (s14-iterative-valid-view rootp issue) 0)
                  (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)
                  (if rootp (unsigned-byte-p 45 (cadar args))
                    (and (signed-byte-p 64 (cadar args))
                         (unsigned-byte-p 64 (cadadr args))
                         (posp (cadadr args))))
                  (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape))
             (and (unsigned-byte-p (if rootp 45 64) x)
                  (s14-iterative-M1-operands-match rootp x d decoded ram rom tape))))
  :hints (("Goal"
           :use (s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
                 s14-intake-iterative-roles-are-the-approved-opcodes
                 (:instance s14-intake-iterative-project-argument-vector
                            (fields (s14-fast-role-values
                                     (cadr (nth pc *s14-native-observer-roles*))
                                     (s14-fast-age-two-payload
                                      (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1)))))
                            (args (cadr (acl2::tp-transaction
                                         (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))
                                         ram rom tape))))
                 (:instance s14-intake-iterative-signed-lane-recovers-the-original-value
                            (fitted (svex-eval (s14-iterative-request-numerator)
                                               (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
                            (selected (svex-eval (s14-fitted-selected-source-expression pc 9)
                                                 (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
                            (encoded (loghead 64 (nth 0 (s14-fast-role-values
                                                        (cadr (nth pc *s14-native-observer-roles*))
                                                        (s14-fast-age-two-payload
                                                         (s14-public-native-base 1 rx2
                                                          (s14-intake-age-two-state prior rx0 rx1)))))))
                            (original (cadar (acl2::tp-args
                                              (cddr (nth pc *s14-pc-insns*))
                                              (s14-entry-locals i j k ell pos) ram rom tape))))
                 (:instance s14-intake-iterative-selected-expressions-encode-actual-source-fields
                            (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
                 (:instance s14-intake-fitted-iterative-request-selects-its-age-two-source
                            (numeratorp t)
                            (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
                 (:instance s14-intake-fitted-iterative-request-selects-its-age-two-source
                            (numeratorp nil)
                            (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1)))))
           :in-theory (union-theories '(s14-intake-iterative-port s14-iterative-request-numerator
                                       s14-iterative-request-denominator s14-iterative-M1-operands-match
                                       acl2::tp-transaction s14-iterative-root-site-p ifix
                                       s14-intake-argument-value-at-position
                                       s14-intake-iterative-request-widths
                                       member-equal (:e binary-append) (:e endp)
                                       (:e equal) (:e nth) (:e car) (:e cdr)
                                       car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s14-intake-iterative-bitand-evaluation
  (equal (svex-eval (svex-call 'bitand (list a b)) env)
         (4vec-bitand (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(defthmd s14-intake-iterative-retained-b-is-supplied-by-the-381-history
  (let ((env (s14-public-native-base 1 issue-rx prior)))
    (implies (and (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
                  (implies (member-equal pc *s14-intake-iterative-sites-using-retained-b*)
                           (and (s14-B-selected-fetch-history-p (s14-native-cold powerup) reset-rx)
                                (equal prior (s14-B-history-actual-state
                                              (s14-native-cold powerup) reset-rx)))))
             (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)))
  :hints (("Goal"
           :cases ((member-equal pc *s14-intake-iterative-sites-using-retained-b*))
           :use (s14-B-cold-and-selected-storage-fetches-establish-the-retained-word)
           :in-theory (union-theories '(s14-intake-iterative-live-data-guard
                                       s14-arithmetic-and s14-arithmetic-eval-known-word
                                       s14-intake-iterative-bitand-evaluation
                                       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
                                       (:e 4vec-bitand) (:e endp) (:e equal) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))
