(in-package "SV")
(include-book "native-exp-rom-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-exp-native-prior-physical-port-value (lane prior rst rx)
  (b* (((mv low &) (s14-native-half-clock prior 0 rst rx nil)))
    (svex-env-lookup (s14-public-register-key (s14-fitted-exp-lane-path lane "mem_t")) low)))

(defund s14-exp-native-board-address-form ()
   *s14-fitted-exp-common-address*)

(defund s14-exp-native-sampled-address (prior rst rx)
   (svex-eval (s14-exp-native-board-address-form)
      (s14-native-exp-low-parameter-environment rst rx prior)))

(defund s14-exp-native-cut-lane-eval (lane prior rst rx)
  (svex-eval (nth lane *s14-fitted-exp-lookup-forms*)
             (acons "sampled-exp-address" (s14-exp-native-sampled-address prior rst rx)
                    (s14-native-exp-low-parameter-environment rst rx prior))))

(local
 (defthmd s14-exp-native-port-register-is-the-normalized-level-zero-driver
   (implies (s14-fitted-exp-memory-input-term lane)
    (equal (s14-exp-native-prior-physical-port-value lane prior rst rx)
           (svex-eval (s14-fitted-exp-normalized-lane lane)
                      (s14-native-exp-low-parameter-environment rst rx prior))))
   :hints (("Goal"
     :use (s14-exp-normalized-native-equation-evaluates-the-actual-low-half-clock-term)
     :in-theory (union-theories '(s14-exp-native-prior-physical-port-value s14-native-half-clock
                   s14-fitted-exp-memory-input-term s14-native-exp-low-parameter-environment
                   s14-public-native-base s14-public-base-env svex-env-lookup-of-svex-alist-eval
                   acl2::mv-nth (:e acl2::mv-nth) (:e zp) car-cons cdr-cons)
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-native-exp-index-induction (lane n cuts)
   (declare (xargs :measure (nfix n)))
   (if (or (zp n) (endp cuts))
       (cons lane cuts)
     (s14-native-exp-index-induction (1+ lane) (1- n) (cdr cuts)))))

(local
 (defthmd s14-covered-port-lookup-is-the-indicated-address-expression
   (implies (and (natp lane) (natp n) (< n (len cuts))
                 (s14-fitted-exp-cuts-reconstruct lane cuts address))
      (equal (s14-fitted-exp-normalized-lane (+ lane n))
             (svex-compose (nth n cuts) (list (cons "sampled-exp-address" address)))))
   :hints (("Goal" :induct (s14-native-exp-index-induction lane n cuts)
             :in-theory (e/d (s14-fitted-exp-cuts-reconstruct hons-equal)
                              (s14-fitted-exp-normalized-lane svex-compose))))))

(local
 (defthmd s14-eight-native-cuts-reconstruct-all-normalized-macro-drivers
   (s14-fitted-exp-cuts-reconstruct 0 *s14-fitted-exp-lookup-forms*
      (s14-exp-native-board-address-form))
   :hints (("Goal" :in-theory (enable s14-exp-native-board-address-form)))))

(defthmd s14-exp-every-actual-low-port-equals-its-compact-address-lookup
  (implies (and (natp lane) (< lane 8) (s14-fitted-exp-memory-input-term lane))
    (equal (s14-exp-native-prior-physical-port-value lane prior rst rx)
           (s14-exp-native-cut-lane-eval lane prior rst rx)))
  :hints (("Goal"
    :use (s14-exp-native-port-register-is-the-normalized-level-zero-driver
           (:instance s14-covered-port-lookup-is-the-indicated-address-expression
                (lane 0) (n lane) (cuts *s14-fitted-exp-lookup-forms*)
                (address (s14-exp-native-board-address-form)))
           s14-eight-native-cuts-reconstruct-all-normalized-macro-drivers)
    :in-theory (union-theories '(s14-exp-native-cut-lane-eval s14-exp-native-sampled-address
          svex-eval-of-svex-compose svex-alist-eval svex-eval fix natp (:e natp) (:e svex-kind) (:e svex-var->name) (:e svar-p) (:e svar-fix)
          (:e len) (:e consp) (:e endp) unicity-of-0 (:e binary-+)
          (:e car) (:e cdr) acons append car-cons cdr-cons)
         (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
