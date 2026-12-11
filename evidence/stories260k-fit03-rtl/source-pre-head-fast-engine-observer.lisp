(in-package "SV")
(include-book "source-pre-head-idle-engine-frames"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-observed-reset-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-typed-idle-registers-start-with-a-zero-busy-word
  (implies (s03-typed-idle-engine-p engine regs)
    (equal (car regs) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-cold s14-div-cold car-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-observed-iterative-busy-words-start-the-two-post-edge-register-vectors
  (let ((observed-post (mv-nth 1 (s03-core-effect-probe-pair env pre post))))
    (and (equal (s260-pin '("core" "divider" . "busy_q") observed-post)
                (car (s03-iterative-post (s260-engine-all-paths :divider) env)))
         (equal (s260-pin '("core" "root" . "busy_q") observed-post)
                (car (s03-iterative-post (s260-engine-all-paths :root) env)))))
  :hints (("Goal"
           :use (s03-the-extended-work-observer-post-snapshot-reads-the-certified-iterative-busy-values
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths *s03-core-issue-busy-paths*))
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths (s260-engine-all-paths :divider)))
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths (s260-engine-all-paths :root))))
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e s03-known-measured-paths-p) (:e s260-engine-all-paths)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-a-released-noniterative-pre-head-clock-keeps-both-engine-observations-idle
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv next pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
      (and (equal (s260-pin '("core" "divider" . "busy_q") observed-post) 0)
           (equal (s260-pin '("core" "root" . "busy_q") observed-post) 0)
           (equal (s03-iterative-engine-saved :divider next) (s03-iterative-engine-saved :divider prior))
           (equal (s03-iterative-engine-saved :root next) (s03-iterative-engine-saved :root prior)))))
  :hints (("Goal"
           :use ((:instance s03-typed-idle-registers-start-with-a-zero-busy-word
                            (engine :divider) (regs (s03-iterative-engine-saved :divider prior)))
                 (:instance s03-typed-idle-registers-start-with-a-zero-busy-word
                            (engine :root) (regs (s03-iterative-engine-saved :root prior)))
                 (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                            (engine :divider))
                 (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                            (engine :root))
                 (:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (engine :divider) (pins pin))
                 (:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (engine :root) (pins pin))
                 (:instance s03-the-observed-iterative-busy-words-start-the-two-post-edge-register-vectors
                            (env (s03-source-edge-environment prior pin common))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin common))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-iterative-opcode member-equal (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
