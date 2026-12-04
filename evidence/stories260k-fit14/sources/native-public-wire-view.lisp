(in-package "SV")
(include-book "native-public-wire" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-public-finite-width-p (width)
 (member-equal width '(1 2 3 4 5 6 7 8 9 10)))
(defun s14-public-finite-fields-p (fields)
 (if (endp fields) t (and (svar-p (caar fields)) (s14-public-finite-width-p (caddar fields))
                           (s14-public-finite-fields-p (cdr fields)))))
(local (defthmd s14-public-limited-term-value
 (implies (s14-public-finite-width-p width)
  (equal (svex-eval (s14-public-limit-term width rhs) env) (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term s14-public-finite-width-p svex-eval svexlist-eval svex-apply)))))
(local (defthmd s14-public-format-unchanged-for-equal-words
 (implies (equal (svex-eval a env-a) (svex-eval b env-b))
  (and (equal (svex-eval (s14-public-status-byte a combination) env-a)
              (svex-eval (s14-public-status-byte b combination) env-b))
       (equal (svex-eval (svex-call 'bitor (list 512 a)) env-a)
              (svex-eval (svex-call 'bitor (list 512 b)) env-b))))
 :hints (("Goal" :in-theory (enable s14-public-status-byte svex-eval svexlist-eval svex-apply)))))
(local (defthmd s14-public-evaluate-native-var
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(defthmd s14-public-new-field-is-the-physical-output
 (implies (and (bitp rst) (bitp rx) (s14-public-finite-width-p (caddr field)))
  (equal (svex-eval (s14-public-control-word field :high) (s14-public-native-base rst rx prior))
         (svex-eval (s14-public-control-word field :old) (s14-public-native-high prior rst rx))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr field)))
                 (:instance s14-public-format-unchanged-for-equal-words
                  (env-a (s14-public-native-base rst rx prior)) (env-b (s14-public-native-high prior rst rx))
                  (a (s14-public-limit-term (caddr field) (s14-public-register-form (cadr field))))
                  (b (s14-public-limit-term (caddr field) (svex-var (s14-public-register-key (cadr field)))))
                  (combination nil))
                 (:instance s14-public-format-unchanged-for-equal-words
                  (env-a (s14-public-native-base rst rx prior)) (env-b (s14-public-native-high prior rst rx))
                  (a (s14-public-limit-term (caddr field) (s14-public-register-form (cadr field))))
                  (b (s14-public-limit-term (caddr field) (svex-var (s14-public-register-key (cadr field)))))
                  (combination t)))
      :in-theory (union-theories '(s14-public-control-word s14-public-limited-term-value
                   s14-public-evaluate-native-var) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-public-all-new-fields-are-the-real-outputs
 (implies (and (bitp rst) (bitp rx) (s14-public-finite-fields-p fields))
 (equal (svex-alist-eval (s14-public-terms-of-fields fields :high) (s14-public-native-base rst rx prior))
        (svex-alist-eval (s14-public-terms-of-fields fields :old) (s14-public-native-high prior rst rx))))
 :hints (("Goal" :induct (s14-public-finite-fields-p fields)
   :in-theory (e/d (s14-public-finite-fields-p s14-public-terms-of-fields svex-alist-eval
                     s14-public-new-field-is-the-physical-output)
     (s14-public-control-word s14-public-native-base s14-public-native-high svex-eval s14-public-finite-width-p
      s14-machine-tables)))))
(defun s14-public-state-view (fields registers)
 (strip-cdrs (svex-alist-eval (s14-public-terms-of-fields fields :old) registers)))
(local (defthmd s14-public-pair-an-alist
 (implies (alistp x) (equal (pairlis$ (strip-cars x) (strip-cdrs x)) x))
 :hints (("Goal" :induct (len x) :in-theory (enable pairlis$ strip-cars strip-cdrs alistp)))))
(local (defthmd s14-public-physical-field-keys
 (implies (s14-public-finite-fields-p fields)
   (equal (strip-cars (svex-alist-eval (s14-public-terms-of-fields fields phase) registers))
          (strip-cars fields)))
 :hints (("Goal" :induct (s14-public-finite-fields-p fields)
   :in-theory (e/d (s14-public-finite-fields-p s14-public-terms-of-fields svex-alist-eval strip-cars)
          (s14-public-control-word svex-eval s14-public-finite-width-p))))))
(local (defthm s14-public-evaluated-form-is-an-alist
 (alistp (svex-alist-eval forms env))
 :hints (("Goal" :induct (svex-alist-eval forms env) :in-theory (e/d (svex-alist-eval alistp) (svex-eval))))))
(local (defthmd s14-public-pair-field-names-and-values
 (implies (s14-public-finite-fields-p fields)
  (equal (pairlis$ (strip-cars fields) (s14-public-state-view fields registers))
         (svex-alist-eval (s14-public-terms-of-fields fields :old) registers)))
 :hints (("Goal" :use ((:instance s14-public-pair-an-alist
                  (x (svex-alist-eval (s14-public-terms-of-fields fields :old) registers)))
               (:instance s14-public-physical-field-keys (phase :old)))
        :in-theory (e/d (s14-public-state-view) (svex-alist-eval s14-public-terms-of-fields
                         strip-cars strip-cdrs pairlis$ s14-public-finite-fields-p))
        :do-not '(preprocess) :do-not-induct t))))
(defund s14-fitted-transmitter-view (registers)
 (list (s14-public-state-view *s14-public-serializer-state* registers)
       (s14-public-state-view *s14-public-tx-state* registers)))
(defthmd s14-real-postedge-uart-equals-transmitter-view-wire
 (implies (and (bitp rst) (bitp rx)
      (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) *s14-fitted-completion-inputs*))
  (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior rst rx))
         (s14-wire-level (s14-fitted-transmitter-view (s14-public-native-high prior rst rx)))))
 :hints (("Goal" :use ((:instance s14-physical-postedge-pin-from-real-clock)
     (:instance s14-actual-board-uart-pin-equals-source-wire-after-the-rising-edge
       (env (s14-public-native-base rst rx prior)))
     (:instance s14-public-all-new-fields-are-the-real-outputs (fields *s14-public-tx-state*))
     (:instance s14-public-pair-field-names-and-values (fields *s14-public-tx-state*)
             (registers (s14-public-native-high prior rst rx))))
  :in-theory (union-theories '(s14-public-tx-source-wire-form s14-fitted-transmitter-view s14-wire-level
              s14-tx-outputs svex-rewrite-top-correct svex-eval-of-svex-subst svexlist-eval
              (:e strip-cars) (:e s14-public-finite-fields-p) car-cons cdr-cons
              (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
