(in-package "SV")
(include-book "source-core-raw-overlay"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-comparison"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-internal-ports" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-extract-greedy-core-clock-bindings (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult source) state) (vl::vl-load *s03-fit14-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (mv (list :elaboration err) nil state moddb aliases))
       (service (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       (core (cdr (assoc-equal "core" (module->insts *s03-service*))))
       ((mv err & local-saved constraints moddb aliases)
        (svex-design-flatten-and-normalize (change-design board :top core)))
       ((when (or err constraints)) (mv (list :flatten-core err constraints) nil state moddb aliases))
       ((mv err resolved-comb resolved-saved constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top service) :verbosep nil))
       ((unless (and (not err) (not constraints) (equal resolved-saved (car (s260-machine)))))
        (mv :different-fit14-service-machine nil state moddb aliases))
       (index (moddb-modname-get-index service moddb))
       ((mv err compiled)
        (s03-compare-core-instance-equations local-saved resolved-saved resolved-comb t t index moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       ((unless (and (equal (car compiled) (car (caddr *s03-core-raw-overlay*)))
                     (equal (nth 3 compiled) (s03-core-raw-delay-expressions))))
        (mv :different-normalized-delay-drivers nil state moddb aliases))
       (data (hons-copy (list (nth 5 compiled) (nth 4 compiled) (nth 2 compiled))))
       ((mv root table & reversed) (s14-pack-object data nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal data (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-greedy-core-clock-bindings-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err data state moddb)
      (with-local-stobj aliases
        (mv-let (err data state moddb aliases)
          (s03-extract-greedy-core-clock-bindings state moddb aliases)
          (mv err data state moddb)))
      (if err (er soft 's03-greedy-core-clock-bindings-event "Could not bind the fit14 core state: ~x0" err)
        (value `(defconst *s03-greedy-core-clock-binding* (s14-unpack-object ',(car data) nil 0 ',(cadr data))))))))

(make-event (s03-greedy-core-clock-bindings-event state))

(defund s03-greedy-core-saved-aliases () (car *s03-greedy-core-clock-binding*))
(defund s03-greedy-core-driver-substitution () (cadr *s03-greedy-core-clock-binding*))
(defund s03-greedy-core-composed-updates () (caddr *s03-greedy-core-clock-binding*))

(defund s03-greedy-core-saved-words (saved)
  (svexlist-eval (s03-greedy-core-saved-aliases) saved))

(defund s03-greedy-service-rising-environment (prior pins fixed)
  (let* ((rst (car pins)) (rx (cadr pins))
         (low (s260-driving-env prior 0 rst rx fixed))
         (next (svex-alist-eval (car (s260-machine)) low)))
    (s260-driving-env next 1 rst rx fixed)))

(defund s03-core-delay-bindings-agree-p (sample-env greedy-env)
  (svex-envs-agree (svexlist-vars (s03-core-raw-delay-expressions))
    (svex-alist-eval (s03-core-driver-substitution) sample-env)
    (svex-alist-eval (s03-greedy-core-driver-substitution) greedy-env)))

(local (defthmd s03-greedy-clock-has-the-checked-saved-state-substitution
  (s03-core-clock-composition-checked-p (s03-greedy-core-saved-aliases)
                                       (car (s260-machine)) (s03-greedy-core-composed-updates))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-clock-composition-checked-p) (:e s260-machine)
                                       (:e s03-greedy-core-saved-aliases) (:e s03-greedy-core-composed-updates))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-greedy-clock-has-the-checked-driver-substitution
  (s03-core-clock-composition-checked-p (s03-core-raw-delay-expressions)
                                       (s03-greedy-core-driver-substitution) (s03-greedy-core-composed-updates))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-clock-composition-checked-p) (:e s03-core-raw-delay-expressions)
                                       (:e s03-greedy-core-driver-substitution) (:e s03-greedy-core-composed-updates))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-clock-substitution-check-establishes-evaluation-equality
  (implies (s03-core-clock-composition-checked-p expressions bindings composed)
    (equal (svexlist-eval composed env)
           (svexlist-eval expressions (svex-alist-eval bindings env))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-clock-composition-checked-p
                                       svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthmd s03-greedy-core-state-advances-by-the-bound-shared-delay-drivers
  (equal (s03-greedy-core-saved-words (mv-nth 0 (s260-instrumented-rise prior pins fixed)))
         (svexlist-eval (s03-core-raw-delay-expressions)
           (svex-alist-eval (s03-greedy-core-driver-substitution) (s03-greedy-service-rising-environment prior pins fixed))))
  :hints (("Goal"
           :use (s03-greedy-clock-has-the-checked-saved-state-substitution
                 s03-greedy-clock-has-the-checked-driver-substitution
                 (:instance s03-clock-substitution-check-establishes-evaluation-equality
                            (expressions (s03-greedy-core-saved-aliases)) (bindings (car (s260-machine)))
                            (composed (s03-greedy-core-composed-updates))
                            (env (s03-greedy-service-rising-environment prior pins fixed)))
                 (:instance s03-clock-substitution-check-establishes-evaluation-equality
                            (expressions (s03-core-raw-delay-expressions)) (bindings (s03-greedy-core-driver-substitution))
                            (composed (s03-greedy-core-composed-updates))
                            (env (s03-greedy-service-rising-environment prior pins fixed))))
           :in-theory (union-theories '(s03-greedy-core-saved-words s03-greedy-service-rising-environment
                                       s260-instrumented-rise mv-nth (:e zp) car-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-and-fit14-service-edges-agree-on-core-state-for-matching-delay-driver-inputs
  (let ((sample-high (s03-engine-rising-env sample-env))
        (greedy-high (s03-greedy-service-rising-environment greedy-prior greedy-pins greedy-fixed)))
    (implies (s03-core-delay-bindings-agree-p sample-high greedy-high)
      (equal (s03-core-saved-words (mv-nth 0 (s03-work-edge sample-env)))
             (s03-greedy-core-saved-words (mv-nth 0 (s260-instrumented-rise greedy-prior greedy-pins greedy-fixed))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-projected-core-state-advances-by-the-bound-source-drivers
                            (env sample-env))
                 (:instance s03-greedy-core-state-advances-by-the-bound-shared-delay-drivers
                            (prior greedy-prior) (pins greedy-pins) (fixed greedy-fixed))
                 (:instance svexlist-eval-when-envs-agree
                            (x (s03-core-raw-delay-expressions))
                            (env1 (svex-alist-eval (s03-core-driver-substitution) (s03-engine-rising-env sample-env)))
                            (env2 (svex-alist-eval (s03-greedy-core-driver-substitution)
                                    (s03-greedy-service-rising-environment greedy-prior greedy-pins greedy-fixed)))))
           :in-theory (union-theories '(s03-core-delay-bindings-agree-p s03-evaluate-core-delay-drivers)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
