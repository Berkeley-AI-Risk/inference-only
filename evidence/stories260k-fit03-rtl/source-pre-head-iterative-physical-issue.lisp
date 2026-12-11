(in-package "SV")
(include-book "source-pre-head-iterative-busy-observation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-launch-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(local (defthmd s03-the-iterative-observed-issue-contacts-are-the-working-issue-contacts
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (and (equal (s260-core-pin "issue" observed-pre) (s03-head-contact "issue" pre))
         (equal (s260-core-pin "op" observed-pre) (s03-head-contact "op" pre))
         (equal (s260-core-pin "multiply" observed-pre) (s03-head-contact "multiply" pre))
         (equal (s260-core-pin "use_w10" observed-pre) (s03-head-contact "use_w10" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin s03-head-contact
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-seven-bit-slot-ages-are-natural
  (implies (unsigned-byte-p 7 age) (natp age))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-natural-slot-age-has-a-natural-successor
  (implies (natp age) (natp (1+ age)))
  :hints (("Goal" :in-theory (enable natp)))))

(local (defthmd s03-a-typed-idle-selected-engine-has-a-zero-busy-bit
  (implies (s03-typed-idle-engine-p engine regs)
    (equal (car regs) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-cold s14-div-cold car-cons (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-released-iterative-slot-observes-only-its-selected-engine-at-the-actual-issue-clock
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (other (if (equal engine :root) :divider :root))
       (code (s03-iterative-opcode engine))
       (op (if (equal engine :root) :isqrt :div))
       (classes (s260-issued-computation observed-pre observed-post)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (member-eq engine '(:root :divider))
                  (equal (car (s14-progress-decode pc pos)) code)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p engine idle)
                  (s03-typed-idle-engine-p other (s03-iterative-engine-saved other prior))
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine age x d idle))
                  (s03-iterative-clock-issue-operands-match-p engine age pre x d))
      (and (equal classes (if (equal age 2) (list engine) nil))
           (equal (s260-issue-events classes owner op args dst)
                  (if (equal age 2) (list (list :issue owner op args dst)) nil)))))
  :hints (("Goal" :cases ((equal engine :root))
           :use (s03-seven-bit-slot-ages-are-natural
                 s03-a-natural-slot-age-has-a-natural-successor
                 (:instance s03-a-typed-idle-selected-engine-has-a-zero-busy-bit
                            (engine (if (equal engine :root) :divider :root))
                            (regs (s03-iterative-engine-saved (if (equal engine :root) :divider :root) prior)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (common (s260-source-configuration)))
                 (:instance s03-a-released-iterative-clock-advances-the-selected-engine-and-holds-the-other-idle-engine
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-work-observer-reads-both-engines-busy-bits-from-the-before-and-after-saved-states
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-iterative-observed-issue-contacts-are-the-working-issue-contacts
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 s03-the-canonical-iterative-slot-busy-bit-tracks-its-active-digits
                 (:instance s03-the-canonical-iterative-slot-busy-bit-tracks-its-active-digits
                            (age (1+ age)))
                 (:instance s03-the-observer-reports-only-the-selected-iterative-engine-and-only-at-issue
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin (s260-source-configuration))
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration))))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                              (s03-source-edge-environment prior pin (s260-source-configuration))
                                              (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                         prior pin (s260-source-configuration))))
                                              (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                         prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-iterative-opcode s260-issue-events member-equal
                                          (:e member-eq) (:e member-equal) (:e equal) (:e endp) (:e consp)
                                          (:e binary-+) (:e car) (:e cdr) (:e natp) (:e unsigned-byte-p))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
