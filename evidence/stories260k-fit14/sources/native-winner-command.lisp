; A fitted winner write requires a live age-seven PC 101/102, as decoded
; from the physical register/command fields independently of the data DFF.
(in-package "SV")
(include-book "native-winner-data" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "snapshot-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local
 (defthmd s14-winner-if-different-meaning
 (equal (svex-eval (s14-winner-if-different control value sample wanted) env)
       (if (and (equal (svex-eval control env) (svex-eval value env))
                (not (equal (svex-eval sample env) (svex-eval wanted env)))) 1 0))
 :hints (("Goal" :in-theory (enable s14-winner-if-different s14-public-limit-term
            svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-bitnot 4vec-bitand 4vec-concat bool->vec)))))
(local (defthm s14-winner-empty-mask-is-unrestricted (svex-env-boolmasks-ok env nil) :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))
(local
 (defthmd s14-winner-low-projections-are-native-half-clock
  (equal (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
     (svex-eval (s14-winner-prerise-pin-term name) (s14-public-native-base rst rx prior)))
  :hints (("Goal" :cases ((svex-lookup name (cadr (s14-machine-tables))))
    :in-theory (union-theories '(s14-native-half-clock s14-public-native-base s14-public-base-env
         s14-winner-prerise-pin-term svex-env-lookup-of-svex-alist-eval
         svex-rewrite-top-correct svex-eval-of-svex-compose svex-alist-eval
         svex-eval-of-quoted (:e svex-quote) (:e svex-kind) (:e svex-quote->val)
         (:e svar-p) (:e svex-alist-eval) (:e svex-eval) binary-append
         car-cons cdr-cons mv-nth (:e mv-nth) (:e zp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun s14-winner-comparison (x y) (svex-call '=== (list x y)))
(defun s14-winner-and-terms (xs)
 (if (endp xs) -1 (svex-call 'bitand (list (car xs) (s14-winner-and-terms (cdr xs))))))
(defun s14-winner-cycle-expected ()
 (let* ((p (s14-snapshot-field-equations)) (pc (nth 11 p)) (age (nth 12 p))
        (busy (nth 9 p)) (fault (nth 10 p)) (rst (nth 7 p))
        (permit (s14-winner-prerise-pin-term "chip/service/n216_7")))
  (s14-public-limit-term 1 (s14-winner-and-terms (list
     (s14-winner-comparison rst 1) (s14-winner-comparison busy 1) (s14-winner-comparison fault 0)
     (s14-winner-comparison permit 1) (s14-winner-comparison age 7)
     (svex-call 'bitor (list (s14-winner-comparison pc 101) (s14-winner-comparison pc 102))))))))
(defun s14-winner-demand-known (fields)
 (if (endp fields) nil
  (cons (s14-winner-comparison (svex-call 'bitxor (list (car fields) (car fields))) 0)
        (s14-winner-demand-known (cdr fields)))))
(defun s14-winner-cycle-verify-known ()
 (let* ((p (s14-snapshot-field-equations)) (pc (nth 11 p)) (age (nth 12 p)) (busy (nth 9 p)) (fault (nth 10 p)) (rst (nth 7 p))
        (permit (s14-winner-prerise-pin-term "chip/service/n216_7"))
        (ce (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*)) (want (s14-winner-cycle-expected)))
  (svex-rewrite-top (s14-winner-if-different
     (s14-winner-and-terms (cons (svex-call '< (list pc 104))
                                (s14-winner-demand-known (list pc age busy fault rst permit))))
       -1 ce want))))
(defun s14-winner-digital-gate (pc age busy fault rst permit)
 (if (and (or (eql pc 101) (eql pc 102)) (eql age 7) (eql busy 1) (eql fault 0) (eql rst 1) (eql permit 1)) 1 0))
(defun s14-winner-public-words (env)
 (let ((p (s14-snapshot-board-fields env)))
  (list (nth 11 p) (nth 12 p) (nth 9 p) (nth 10 p) (nth 7 p)
   (svex-eval (s14-winner-prerise-pin-term "chip/service/n216_7") env))))
(defun s14-winner-public-gate (p)
 (s14-winner-digital-gate (nth 0 p) (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p)))
(defun s14-winner-public-domain (p)
 (and (natp (nth 0 p)) (< (nth 0 p) 104)
      (integerp (nth 1 p)) (bitp (nth 2 p)) (bitp (nth 3 p)) (bitp (nth 4 p)) (bitp (nth 5 p))))
(local (defthmd s14-winner-known-xor-zero
 (implies (integerp x) (equal (4vec-bitxor x x) 0))
 :hints (("Goal" :in-theory (enable 4vec-bitxor 2vec-p 2vec 2vec->val 4vec->upper 4vec->lower)))))
(local (defthmd s14-winner-term-known-inputs-asserted
 (implies (integer-listp (svexlist-eval xs env))
          (equal (svex-eval (s14-winner-and-terms (s14-winner-demand-known xs)) env) -1))
 :hints (("Goal" :induct (len xs) :in-theory (e/d (s14-winner-and-terms s14-winner-demand-known s14-winner-comparison
        svex-eval svexlist-eval svex-apply s14-winner-known-xor-zero 4vec-=== 4vec-equiv bool->vec integer-listp)
        (4vec-bitxor 4vec-bitand))))))
(local (defthmd s14-winner-caseeq-eval
 (equal (svex-eval (s14-winner-comparison x y) env)
        (if (equal (svex-eval x env) (svex-eval y env)) -1 0))
 :hints (("Goal" :in-theory (enable s14-winner-comparison svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv bool->vec)))))
(local (defthmd s14-winner-and-eval-cons
 (equal (svex-eval (s14-winner-and-terms (cons a tail)) env)
    (4vec-bitand (svex-eval a env) (svex-eval (s14-winner-and-terms tail) env)))
 :hints (("Goal" :in-theory (e/d (s14-winner-and-terms svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd s14-winner-or-two-eval
 (equal (svex-eval (svex-call 'bitor (list a b)) env)
    (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd s14-winner-limit-eval
 (equal (svex-eval (s14-public-limit-term 1 a) env) (4vec-concat 1 (svex-eval a env) 0))
 :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply) (4vec-concat))))))
(local (defthmd s14-winner-and-empty-eval
 (equal (svex-eval (s14-winner-and-terms nil) env) -1)
 :hints (("Goal" :in-theory (enable s14-winner-and-terms svex-eval)))))
(local (defthm s14-winner-eval-nth-field
 (implies (and (natp n) (< n (len terms)))
   (equal (svex-eval (nth n terms) env) (nth n (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth n terms) :in-theory (enable nth svexlist-eval)))))
(local (defthm s14-winner-field-count (equal (len (s14-snapshot-field-equations)) 22)))
(local
 (defthmd s14-winner-expected-expression-is-the-instruction-decode
  (equal (svex-eval (s14-winner-cycle-expected) env)
         (s14-winner-public-gate (s14-winner-public-words env)))
  :hints (("Goal" :in-theory (union-theories
   '(s14-winner-cycle-expected s14-winner-public-gate s14-winner-public-words s14-winner-digital-gate
     s14-snapshot-board-fields s14-winner-eval-nth-field s14-winner-field-count
     s14-winner-and-eval-cons s14-winner-or-two-eval s14-winner-limit-eval s14-winner-and-empty-eval s14-winner-caseeq-eval
     nth car-cons cdr-cons (:e zp) (:e binary-+) (:e nth) (:e natp) (:e <) (:e equal) (:e 4vec-bitor) (:e 4vec-bitand)
     (:e 4vec-concat) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
    (theory 'minimal-theory)) :do-not-induct t))))
(local
 (defthmd s14-winner-less-eval
  (implies (and (integerp (svex-eval x env)) (< (svex-eval x env) 104))
   (equal (svex-eval (svex-call '< (list x 104)) env) -1))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-< 2vec-p 2vec->val bool->vec
          4vec->upper 4vec->lower) ())))))
(local
 (defthmd s14-winner-known-public-domain-gives-guard
  (let* ((p (s14-snapshot-field-equations)) (pc (nth 11 p)) (age (nth 12 p)) (busy (nth 9 p)) (fault (nth 10 p)) (rst (nth 7 p))
      (permit (s14-winner-prerise-pin-term "chip/service/n216_7")))
   (implies (s14-winner-public-domain (s14-winner-public-words env))
    (equal (svex-eval (s14-winner-and-terms (cons (svex-call '< (list pc 104))
             (s14-winner-demand-known (list pc age busy fault rst permit)))) env) -1)))
  :hints (("Goal" :use ((:instance s14-winner-term-known-inputs-asserted
    (xs (let ((p (s14-snapshot-field-equations))) (list (nth 11 p) (nth 12 p) (nth 9 p) (nth 10 p) (nth 7 p)
                 (s14-winner-prerise-pin-term "chip/service/n216_7"))))))
    :in-theory (union-theories '(s14-winner-public-domain s14-winner-public-words s14-snapshot-board-fields
        s14-winner-and-eval-cons s14-winner-less-eval s14-winner-eval-nth-field s14-winner-field-count
        integer-listp svexlist-eval bitp natp nth car-cons cdr-cons (:e zp) (:e binary-+) (:e nth) (:e natp) (:e <) (:e 4vec-bitand)
        (:e integerp) (:e equal) (:e consp) car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not-induct t))))
(local
 (defthmd s14-winner-guarded-difference-actual-enable
  (implies (and (s14-winner-public-domain (s14-winner-public-words env))
                (equal (svex-eval (s14-winner-cycle-verify-known) env) 0))
   (equal (svex-eval (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*) env)
          (s14-winner-public-gate (s14-winner-public-words env))))
  :hints (("Goal" :use ((:instance s14-winner-if-different-meaning
       (control (let* ((p (s14-snapshot-field-equations)) (pc (nth 11 p)))
             (s14-winner-and-terms (cons (svex-call '< (list pc 104)) (s14-winner-demand-known
                 (list pc (nth 12 p) (nth 9 p) (nth 10 p) (nth 7 p)
                   (s14-winner-prerise-pin-term "chip/service/n216_7")))))))
       (value -1) (sample (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*))
       (wanted (s14-winner-cycle-expected))) s14-winner-known-public-domain-gives-guard
             s14-winner-expected-expression-is-the-instruction-decode)
    :in-theory (union-theories '(s14-winner-cycle-verify-known svex-rewrite-top-correct
          svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal))
     (theory 'minimal-theory)) :do-not-induct t))))
(make-event (let* ((t1 (s14-winner-cycle-verify-known)) (p (s14-snapshot-checked-region-certificate t1 nil)))
 (value `(defthmd s14-native-winner-enable-is-the-six-field-instruction-decode
   (implies (s14-winner-public-domain (s14-winner-public-words env))
    (equal (svex-eval (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*) env)
           (s14-winner-public-gate (s14-winner-public-words env))))
   :hints (("Goal" :use (s14-winner-guarded-difference-actual-enable
         (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
          (term (s14-winner-cycle-verify-known)) (bools nil) (proof ',p)))
    :in-theory (union-theories '((:e s14-winner-cycle-verify-known) (:e s14-snapshot-verified-proof)
             (:e svar-boolmasks-p) s14-winner-empty-mask-is-unrestricted (:e equal))
         (theory 'minimal-theory)) :do-not-induct t))))))
; The sixth original input is the actual service cancellation gate. A zero is CLEAR.
(defun s14-winner-native-command-fields (prior rst rx)
 (b* ((p (s14-snapshot-board-fields (s14-public-native-base rst rx prior)))
      ((mv & sample) (s14-native-half-clock prior 0 rst rx nil)))
    (list (nth 11 p) (nth 12 p) (nth 9 p) (nth 10 p) (nth 7 p)
          (svex-env-lookup "chip/service/n216_7" sample))))
(local (defthmd s14-winner-command-fields-are-original-contacts
 (equal (s14-winner-native-command-fields prior rst rx)
        (s14-winner-public-words (s14-public-native-base rst rx prior)))
 :hints (("Goal" :in-theory (union-theories
    '(s14-winner-native-command-fields s14-winner-public-words s14-winner-low-projections-are-native-half-clock)
    (theory 'minimal-theory))))))
(defthmd s14-fitted-winner-writes-only-on-pc101-or-pc102-age-seven-with-live-permit
 (let* ((sample (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
        (p (s14-winner-native-command-fields prior rst rx)))
  (implies (s14-winner-public-domain p)
   (equal (svex-env-lookup *s14-winner-clock-enable-name* sample) (s14-winner-public-gate p))))
 :hints (("Goal" :use ((:instance s14-native-winner-enable-is-the-six-field-instruction-decode
                          (env (s14-public-native-base rst rx prior)))
      (:instance s14-winner-low-projections-are-native-half-clock (name *s14-winner-clock-enable-name*)))
    :in-theory (union-theories '(s14-winner-command-fields-are-original-contacts) (theory 'minimal-theory)))))
(local (defthm s14-winner-command-gate-is-a-bit (bitp (s14-winner-public-gate p))
 :hints (("Goal" :in-theory (enable s14-winner-public-gate s14-winner-digital-gate)))))
(defthmd s14-fitted-winner-updates-from-actual-result-at-the-two-stores-and-frames-all-other-clocks
 (let* ((p (s14-winner-native-command-fields prior rst rx))
        (sample (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
  (implies (and (bitp rst) (bitp rx) (s14-winner-public-domain p))
   (equal (svex-env-lookup (s14-public-register-key "winner") (s14-public-native-high prior rst rx))
      (if (eql (s14-winner-public-gate p) 1) (s14-winner-sampled-bus *s14-winner-data-contact-names* sample)
          (4vec-concat 9 (svex-env-lookup (s14-public-register-key "winner") prior) 0)))))
 :hints (("Goal" :use (s14-fitted-winner-writes-only-on-pc101-or-pc102-age-seven-with-live-permit
               s14-winner-rising-edge-captures-nine-actual-result-pins-or-retains-the-prior)
    :in-theory (union-theories '(s14-winner-command-gate-is-a-bit) (theory 'minimal-theory)))))
(local (defthmd s14-winner-known-nine-retained
 (implies (integerp x) (unsigned-byte-p 9 (4vec-concat 9 x 0)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower)))))
(defthmd s14-known-winner-survives-every-legal-clock-with-known-selected-data
 (let* ((p (s14-winner-native-command-fields prior rst rx)) (old (svex-env-lookup (s14-public-register-key "winner") prior))
        (d (s14-winner-sampled-bus *s14-winner-data-contact-names* (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))))
  (implies (and (bitp rst) (bitp rx) (s14-winner-public-domain p)
       (if (eql (s14-winner-public-gate p) 1) (unsigned-byte-p 9 d) (integerp old)))
   (unsigned-byte-p 9 (svex-env-lookup (s14-public-register-key "winner") (s14-public-native-high prior rst rx)))))
 :hints (("Goal" :use s14-fitted-winner-updates-from-actual-result-at-the-two-stores-and-frames-all-other-clocks
     :in-theory (union-theories '(s14-winner-known-nine-retained) (theory 'minimal-theory)) :do-not-induct t)))
