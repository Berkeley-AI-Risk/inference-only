(in-package "SV")
(include-book "source-sampled-head-engine-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-complete-head-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defconst *s03-head-busy-word-projections*
  (list (car *s03-head-saved-cursor-expressions*)
        (car (s03-iterative-saved-registers :divider))
        (car (s03-iterative-saved-registers :root)))))

(local (defconst *s03-head-raw-busy-next-equations*
  (s03-lookup-equations *s03-saved-parked-core-keys* (car *s03-machine*))))

(local (defconst *s03-head-cropped-busy-next-equations*
  (svexlist-rewrite-top (svexlist-subst *s03-head-busy-word-projections* (car *s03-machine*)))))

(local (defthmd s03-the-compiled-busy-delays-fit-the-one-bit-observer-projections-after-every-clock
  (s03-four-state-list-equal-p *s03-head-raw-busy-next-equations* *s03-head-cropped-busy-next-equations*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-list-equal-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-physical-raw-busy-results-select-the-three-actual-saved-state-keys
  (equal (svexlist-eval *s03-head-raw-busy-next-equations* env)
         (svexlist-eval *s03-saved-parked-core-keys* (svex-alist-eval (car *s03-machine*) env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-env-lookup-of-svex-alist-eval
                                        svex-env-fastlookup svex-eval (:e svex-kind) (:e svex-lookup)
                                        (:e svex-var->name) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-physical-cropped-busy-results-project-the-three-saved-engine-states
  (equal (svexlist-eval *s03-head-cropped-busy-next-equations* env)
         (svexlist-eval *s03-head-busy-word-projections* (svex-alist-eval (car *s03-machine*) env)))
  :hints (("Goal"
           :use ((:instance svexlist-eval-of-svexlist-subst
                            (pat *s03-head-busy-word-projections*) (al (car *s03-machine*)))
                 (:instance svexlist-rewrite-top-correct
                            (x (svexlist-subst *s03-head-busy-word-projections* (car *s03-machine*))) (verbosep nil)))
           :in-theory (union-theories '((:e svexlist-rewrite-top) (:e svexlist-subst))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-saved-busy-projections-after-a-real-clock-recover-the-raw-stored-bits
  (let ((next (mv-nth 0 (s03-work-edge env))))
    (equal (svexlist-eval *s03-saved-parked-core-keys* next)
           (svexlist-eval *s03-head-busy-word-projections* next)))
  :hints (("Goal"
           :use (s03-the-compiled-busy-delays-fit-the-one-bit-observer-projections-after-every-clock
                 (:instance s03-four-state-list-equal-denotes
                            (xs *s03-head-raw-busy-next-equations*) (ys *s03-head-cropped-busy-next-equations*)
                            (env (s03-engine-rising-env env)))
                 (:instance s03-the-physical-raw-busy-results-select-the-three-actual-saved-state-keys
                            (env (s03-engine-rising-env env)))
                 (:instance s03-the-physical-cropped-busy-results-project-the-three-saved-engine-states
                            (env (s03-engine-rising-env env))))
           :in-theory (union-theories '(s03-work-edge mv-nth car-cons cdr-cons (:e zp)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-saved-busy-projections-after-nonempty-pins-recover-the-raw-stored-bits
  (let ((next (s03-service-state-after-pins pins prior common)))
    (implies (consp pins)
      (equal (svexlist-eval *s03-saved-parked-core-keys* next)
             (svexlist-eval *s03-head-busy-word-projections* next))))
  :hints (("Goal"
           :induct (s03-service-state-after-pins pins prior common)
           :in-theory (union-theories '(s03-service-state-after-pins endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :use ((:instance s03-the-saved-busy-projections-after-a-real-clock-recover-the-raw-stored-bits
                            (env (s03-source-edge-environment prior (car pins) common)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins))))))))

(local (defthmd s03-the-physical-parked-projection-reads-the-three-saved-busy-bits
  (equal (svexlist-eval *s03-head-busy-word-projections* saved)
         (list (car (s03-head-saved-cursor saved))
               (car (s03-iterative-engine-saved :divider saved))
               (car (s03-iterative-engine-saved :root saved))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-head-saved-cursor s03-iterative-engine-saved
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-iterative-saved-registers) car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-stopped-source-head-after-real-pins-with-typed-idle-divider-and-root-is-physically-parked
  (let ((saved (s03-service-state-after-pins pins prior common)))
    (implies (and (consp pins) (equal (car (s03-head-saved-cursor saved)) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider saved))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root saved)))
      (s03-physical-core-engines-are-parked-p saved)))
  :hints (("Goal"
           :use (s03-the-saved-busy-projections-after-nonempty-pins-recover-the-raw-stored-bits
                 (:instance s03-the-physical-parked-projection-reads-the-three-saved-busy-bits
                            (saved (s03-service-state-after-pins pins prior common))))
           :in-theory (union-theories '(s03-physical-core-engines-are-parked-p s03-typed-idle-engine-p
                                        s14-div-cold s14-root-cold car-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((head '(append clear macs))
       (rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (source `(s03-service-state-after-pins ,head prior ,common))
       (idle '((s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
               (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))))
    `(defthmd stories260k-fit03-the-complete-related-head-parks-the-three-physical-engine-busy-registers
       (implies (and (natp edge) (acl2::tp-pins-p ,head) (equal (len clear) 4096) (equal (len macs) 262144)
                     (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                     (equal (s03-core-saved-fault prior) 0) (equal (car (s03-service-sampler-state prior)) 0)
                     (s03-head-command-state-p prior sampled cursor)
                     (acl2::s03-reference-logit-clear-pin-state-p ,rom pos sampled)
                     (equal (acl2::tp-get :index sampled) 0) (equal (acl2::tp-get :age sampled) 0)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled)
                     ,@idle)
         (and (s03-physical-core-engines-are-parked-p ,source)
              ,@(loop$ for engine in '(:divider :root) collect
                  `(equal (s03-iterative-engine-saved ,engine ,source) (s03-iterative-engine-saved ,engine prior)))))
       :hints (("Goal"
                :use (stories260k-fit03-a-complete-related-binary-head-releases-every-real-clock-and-preserves-the-command-relation
                      (:instance s03-a-stopped-source-head-after-real-pins-with-typed-idle-divider-and-root-is-physically-parked
                                 (pins ,head) (common ,common))
                      ,@(loop$ for engine in '(:divider :root) collect
                          `(:instance stories260k-fit03-every-released-binary-head-prefix-preserves-the-physical-idle-engine-registers
                                      (engine ,engine) (pins ,head) (common ,common))))
                :in-theory (union-theories '(acl2::len-of-append acl2::consp-of-append acl2::len-when-atom
                                             (:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                             (:e binary-+) (:e member-equal) (:e <) (:e equal) car-cons)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
