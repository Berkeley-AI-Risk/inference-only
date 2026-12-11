(in-package "SV")
(include-book "source-sampled-clear-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-clear-parked-assignments*
  (s03-lookup-equations *s03-saved-parked-core-keys* *s03-head-composed-state-transition*)))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-parked-assignments-proof*
    (s03-clear-with-nonzero-observation *s03-clear-parked-assignments*) 0)))

(local (defthmd s03-the-exact-clear-successor-assigns-zero-to-all-three-saved-busy-words
  (and (equal (len *s03-clear-parked-assignments*) 3)
       (s260-checked-equality-p (s03-clear-with-nonzero-observation *s03-clear-parked-assignments*)
                               0 *s03-clear-parked-assignments-proof*))
  :hints (("Goal" :in-theory (union-theories '((:e len) (:e equal) (:e s03-clear-with-nonzero-observation)
                                             (:e s260-checked-equality-p))
                                           (theory 'minimal-theory))))))

(local (defthmd s03-the-clear-busy-assignments-are-the-selected-saved-state-cells
  (equal (svexlist-eval *s03-clear-parked-assignments* env)
         (svexlist-eval *s03-saved-parked-core-keys* (svex-alist-eval *s03-head-composed-state-transition* env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil
                                        svex-env-lookup-of-svex-alist-eval svex-env-fastlookup svex-eval
                                        (:e svex-kind) (:e svex-lookup) (:e svex-var->name) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-evaluating-the-clear-clock-cons-retains-the-rising-bit
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthm s03-evaluating-the-clear-low-clock-is-constant
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-the-clear-rising-composition-uses-the-actual-work-environment
  (equal (append (svex-alist-eval *s03-head-cursor-rising-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-evaluating-the-clear-clock-cons-retains-the-rising-bit (updates *s03-service-low-state*))
                 s03-evaluating-the-clear-low-clock-is-constant
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-engine-rising-env (:e svex-alist-compose) acons binary-append
                                        car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-an-accepted-physical-clear-parks-the-three-actual-saved-busy-registers
  (let ((next (mv-nth 0 (s03-work-edge env)))
        (pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s260-pin "clear" pre) 1)
      (s03-physical-core-engines-are-parked-p next)))
  :hints (("Goal"
           :use (s03-the-exact-clear-successor-assigns-zero-to-all-three-saved-busy-words
                 s03-the-clear-busy-assignments-are-the-selected-saved-state-cells
                 s03-the-clear-rising-composition-uses-the-actual-work-environment
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*))
                 (:instance s03-a-checked-clear-conflict-certificate-proves-the-observations-are-zero
                            (expressions *s03-clear-parked-assignments*)
                            (proof *s03-clear-parked-assignments-proof*)))
           :in-theory (union-theories '(s03-physical-core-engines-are-parked-p s03-work-edge
                                        (:e svex-alist-compose) mv-nth car-cons cdr-cons (:e zp) (:e repeat) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
