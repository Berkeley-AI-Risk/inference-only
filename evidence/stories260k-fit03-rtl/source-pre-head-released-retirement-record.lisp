(in-package "SV")
(include-book "source-pre-head-retirement-physical-writes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-engine-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-first-saved-engine-word-is-zero-when-typed-idle
  (implies (s03-typed-idle-engine-p engine regs)
    (equal (car regs) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-cold s14-div-cold car-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-retirement-age-contact-is-the-cursor-age
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc age i j k ell pos limit))
    (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-actual-retirement-busy-probes-are-the-heads-of-both-post-engine-vectors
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

(local (defthmd s03-the-post-retirement-observer-reads-the-saved-engine-busy-words
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv next pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post)))
    (implies (equal (car pin) 1)
      (and (equal (s260-pin '("core" "divider" . "busy_q") observed-post)
                  (car (s03-iterative-engine-saved :divider next)))
           (equal (s260-pin '("core" "root" . "busy_q") observed-post)
                  (car (s03-iterative-engine-saved :root next))))))
  :hints (("Goal"
           :use ((:instance s03-the-actual-retirement-busy-probes-are-the-heads-of-both-post-engine-vectors
                            (env (s03-source-edge-environment prior pin common))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (pins pin) (engine :divider))
                 (:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (pins pin) (engine :root)))
           :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-released-retirement-with-typed-idle-successors-reports-only-physical-core-writes
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv next pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post)))
    (implies (and (equal (car pin) 1) (member-equal age '(7 127))
                  (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root next)))
      (equal (s03-observed-core-edge prior pin owner earlier-reads)
             (mv next (s260-effect-rows :write owner (s03-measured-core-write-rows observed-pre observed-post))
                 nil (s260-tape-row t observed-pre observed-post)))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-retirement-age-contact-is-the-cursor-age
                            (pre (mv-nth 1 (s03-work-edge
                                             (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-the-post-retirement-observer-reads-the-saved-engine-busy-words
                            (common (s260-source-configuration)))
                 (:instance s03-the-first-saved-engine-word-is-zero-when-typed-idle
                            (engine :divider) (regs (s03-iterative-engine-saved :divider
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 (:instance s03-the-first-saved-engine-word-is-zero-when-typed-idle
                            (engine :root) (regs (s03-iterative-engine-saved :root
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 (:instance s03-the-measured-retirement-observer-reports-exactly-the-core-write-rows
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-observed-core-edge (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
