(in-package "SV")
(include-book "source-pre-head-idle-engine-frames"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-busy-observation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-either-iterative-transition-has-idle-registers-before-the-issue-edge
  (implies (member-equal age '(0 1))
    (and (equal (s03-iterative-slot-registers engine age x d idle) idle)
         (equal (s03-iterative-slot-registers engine (1+ age) x d idle) idle)
         (s03-iterative-clock-issue-operands-match-p engine age pre x d)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-iterative-slot-registers s14-root-slot-state s14-div-slot-state
                                        s03-iterative-clock-issue-operands-match-p member-equal
                                        (:e <) (:e binary-+) (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-pre-head-intake-clock-holds-both-typed-idle-engines
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (other (if (equal engine :root) :divider :root))
       (words (s03-iterative-engine-saved engine prior)))
    (implies (and (member-equal age '(0 1)) (member-equal engine '(:root :divider))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p engine words)
                  (s03-typed-idle-engine-p other (s03-iterative-engine-saved other prior)))
      (equal (s03-iterative-engine-saved engine next) words)))
  :hints (("Goal"
           :cases ((equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine)))
           :use (s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                 (:instance s03-a-released-iterative-clock-advances-the-selected-engine-and-holds-the-other-idle-engine
                            (pins pin) (x 0) (d 1) (idle (s03-iterative-engine-saved engine prior)))
                 (:instance s03-either-iterative-transition-has-idle-registers-before-the-issue-edge
                            (x 0) (d 1) (idle (s03-iterative-engine-saved engine prior))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))
           :in-theory (union-theories '(s03-iterative-slot-operand-domain-p (:e unsigned-byte-p)
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-a-typed-saved-idle-engine-has-a-zero-busy-word
  (implies (s03-typed-idle-engine-p engine regs)
    (equal (car regs) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-cold s14-div-cold car-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-pre-head-intake-clock-observes-no-busy-engine-before-or-after-the-edge
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (divider '("core" "divider" . "busy_q"))
       (root '("core" "root" . "busy_q")))
    (implies (and (member-equal age '(0 1))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
      (and (equal (s260-pin divider observed-pre) 0)
           (equal (s260-pin root observed-pre) 0)
           (equal (s260-pin divider observed-post) 0)
           (equal (s260-pin root observed-post) 0))))
  :hints (("Goal"
           :use ((:instance s03-a-released-pre-head-intake-clock-holds-both-typed-idle-engines (engine :divider))
                 (:instance s03-a-released-pre-head-intake-clock-holds-both-typed-idle-engines (engine :root))
                 (:instance s03-a-typed-saved-idle-engine-has-a-zero-busy-word
                            (engine :divider) (regs (s03-iterative-engine-saved :divider prior)))
                 (:instance s03-a-typed-saved-idle-engine-has-a-zero-busy-word
                            (engine :root) (regs (s03-iterative-engine-saved :root prior)))
                 (:instance s03-the-work-observer-reads-both-engines-busy-bits-from-the-before-and-after-saved-states
                            (pins pin)))
           :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
