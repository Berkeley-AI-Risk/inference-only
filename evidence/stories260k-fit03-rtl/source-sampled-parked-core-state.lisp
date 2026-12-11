(in-package "SV")
(include-book "source-sampled-parked-iterative-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-state-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s03-saved-parked-core-keys*
  (cons *s03-parked-observer-busy-key* *s03-iterative-busy-saved-keys*))

(defund s03-physical-core-engines-are-parked-p (saved)
  (equal (svexlist-eval *s03-saved-parked-core-keys* saved) '(0 0 0)))

(local (defconst *s03-saved-parked-core-next-equations*
  (s03-lookup-equations *s03-saved-parked-core-keys* *s03-head-composed-state-transition*)))

(local (defconst *s03-parked-core-reset-binding* '(("rst_n" . 0))))

(local (defthmd s03-the-actual-three-core-busy-assignments-reduce-to-zero-on-reset
  (s03-four-state-list-equal-p
    (s260-specialize-expressions *s03-saved-parked-core-next-equations* *s03-parked-core-reset-binding*)
    '(0 0 0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e s03-four-state-list-equal-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-parked-state-projections-are-saved-machine-delays
  (let ((keys (svexlist-vars *s03-saved-parked-core-keys*)))
    (and (equal (svarlist-fix keys) keys)
         (subsetp-equal keys (svarlist-fix (svex-alist-keys (car *s03-machine*))))
         (not (intersectp-equal keys (list* "rst_n" "uart_rx" *s03-fixed-config-keys*)))
         (equal (len *s03-saved-parked-core-next-equations*) 3)))
  :hints (("Goal" :in-theory (union-theories '((:e svarlist-fix) (:e svexlist-vars) (:e subsetp-equal)
                                              (:e intersectp-equal) (:e len) (:e svex-alist-keys))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-supplying-the-most-recent-physical-saved-state-preserves-the-three-busy-words
  (equal (svexlist-eval *s03-saved-parked-core-keys* (s03-source-edge-environment prior pins common))
         (svexlist-eval *s03-saved-parked-core-keys* prior))
  :hints (("Goal"
           :use (s03-the-parked-state-projections-are-saved-machine-delays
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-saved-parked-core-keys*)))
           :in-theory (theory 'minimal-theory)))))

(defthmd s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
  (implies (and (equal (car pins) 1) (s03-physical-core-engines-are-parked-p prior))
    (s260-binding-agrees-p *s03-parked-issue-busy-bindings*
      (s03-source-edge-environment prior pins common)))
  :hints (("Goal"
           :use (s03-supplying-the-most-recent-physical-saved-state-preserves-the-three-busy-words)
           :in-theory (e/d (s03-physical-core-engines-are-parked-p s260-binding-agrees-p
                            svexlist-eval-of-cons svexlist-eval-nil
                            svex-eval svex-kind svex-var->name svex-env-lookup-of-cons-split
                            s03-source-edge-environment)
                           (svex-env-lookup svex-env-extract s03-source-config))
           :do-not-induct t)))

(local (defthmd s03-the-asserted-physical-reset-supplies-the-parking-reset-binding
  (implies (equal (car pins) 0)
    (s260-binding-agrees-p *s03-parked-core-reset-binding* (s03-source-edge-environment prior pins common)))
  :hints (("Goal"
           :in-theory (e/d (s260-binding-agrees-p svex-env-lookup-of-cons-split s03-source-edge-environment)
                           (svex-env-lookup svex-env-extract s03-source-config))
           :do-not-induct t))))

(local (defthmd s03-the-compiled-parked-next-words-are-the-selected-saved-state-cells
  (equal (svexlist-eval *s03-saved-parked-core-next-equations* env)
         (svexlist-eval *s03-saved-parked-core-keys* (svex-alist-eval *s03-head-composed-state-transition* env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil
                                        svex-env-lookup-of-svex-alist-eval svex-env-fastlookup svex-eval
                                        (:e svex-kind) (:e svex-lookup) (:e svex-var->name) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-evaluated-parking-alist-retains-the-rising-clock-bit
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-the-evaluated-parking-clock-zero-binding-is-constant
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-the-parking-composition-uses-the-actual-source-rising-environment
  (equal (append (svex-alist-eval *s03-head-cursor-rising-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-the-evaluated-parking-alist-retains-the-rising-clock-bit
                            (updates *s03-service-low-state*))
                 s03-the-evaluated-parking-clock-zero-binding-is-constant
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-engine-rising-env (:e svex-alist-compose) acons binary-append
                                        car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-core-parking-composed-edges-evaluate-the-exact-source-successor
  (equal (svex-alist-eval *s03-head-composed-state-transition* env) (mv-nth 0 (s03-work-edge env)))
  :hints (("Goal"
           :use (s03-the-parking-composition-uses-the-actual-source-rising-environment
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*)))
           :in-theory (union-theories '(s03-work-edge (:e svex-alist-compose) car-cons cdr-cons mv-nth (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-asserted-reset-parks-the-actual-core-divider-and-root-busy-registers
  (b* (((mv next & &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (equal (car pins) 0)
      (s03-physical-core-engines-are-parked-p next)))
  :hints (("Goal"
           :use (s03-the-actual-three-core-busy-assignments-reduce-to-zero-on-reset
                 s03-the-asserted-physical-reset-supplies-the-parking-reset-binding
                 (:instance s03-the-compiled-parked-next-words-are-the-selected-saved-state-cells
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-core-parking-composed-edges-evaluate-the-exact-source-successor
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-saved-parked-core-next-equations*) (bindings *s03-parked-core-reset-binding*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-saved-parked-core-next-equations* *s03-parked-core-reset-binding*))
                            (ys '(0 0 0)) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-physical-core-engines-are-parked-p svexlist-eval-of-cons svexlist-eval-nil
                                        svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defconst *s03-parked-core-start-observation*
  (car (s260-specialize-expressions (s03-work-low-equations '("start"))
                                   *s03-parked-issue-busy-bindings*))))

(local (defconst *s03-parked-core-released-next*
  (s260-specialize-expressions *s03-saved-parked-core-next-equations* *s03-parked-issue-busy-bindings*)))

(local (defconst *s03-parked-core-no-start-guard*
  (svex-call 'bitand (list 1 (svex-call '=== (list *s03-parked-core-start-observation* 0))))))

(local (defconst *s03-parked-core-no-start-conflict*
  (s03-command-with-nonzero-observation *s03-parked-core-no-start-guard* *s03-parked-core-released-next*)))

(local (make-event
  (s260-lrat-equality-event '*s03-parked-core-no-start-proof* *s03-parked-core-no-start-conflict* 0)))

(local (defthmd s03-the-released-parked-core-without-start-has-a-checked-inactive-successor
  (and (s03-known-measured-paths-p '("start") *s03-work-probe-equations*)
       (equal (len *s03-parked-core-released-next*) 3)
       (s260-checked-equality-p *s03-parked-core-no-start-conflict* 0 *s03-parked-core-no-start-proof*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e len) (:e equal)
                                        (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-defined-zero-start-word-enables-the-parked-core-guard
  (implies (equal (svex-eval *s03-parked-core-start-observation* env) 0)
    (equal (svex-eval *s03-parked-core-no-start-guard* env) 1))
  :hints (("Goal"
           :in-theory (e/d (svex-eval-of-svex-call svex-apply svexlist-eval-of-cons svexlist-eval-nil
                            svex-eval-of-quoted 4vec-=== bool->vec 2vec 4vec-bitand 3vec-bitand)
                           (svex-eval))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-clock-without-a-start-keeps-the-three-actual-core-engines-parked
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (equal (car pins) 1) (s03-physical-core-engines-are-parked-p prior)
                  (equal (s260-pin "start" pre) 0))
      (s03-physical-core-engines-are-parked-p next)))
  :hints (("Goal"
           :use (s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                 s03-the-released-parked-core-without-start-has-a-checked-inactive-successor
                 (:instance s03-a-defined-zero-start-word-enables-the-parked-core-guard
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths '("start")) (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-work-low-equations '("start"))) (bindings *s03-parked-issue-busy-bindings*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-saved-parked-core-next-equations*) (bindings *s03-parked-issue-busy-bindings*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-parked-core-no-start-guard*) (checks *s03-parked-core-released-next*)
                            (proof *s03-parked-core-no-start-proof*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-compiled-parked-next-words-are-the-selected-saved-state-cells
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-core-parking-composed-edges-evaluate-the-exact-source-successor
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-physical-core-engines-are-parked-p s03-measured-paths s260-pin
                                        svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons cons-equal
                                        (:e svar) (:e endp) (:e repeat) (:e s03-work-low-equations)
                                        (:e s260-specialize-expressions) (:e s03-command-with-nonzero-observation))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
