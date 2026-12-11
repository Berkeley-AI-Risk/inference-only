(in-package "SV")
(include-book "source-pre-head-iterative-busy-observation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-scheduled-iterative-hold-cannot-raise-the-busy-bit
  (implies (and (natp age) (<= 3 age) (< age 127))
    (or (equal (car (s03-iterative-slot-registers engine (1+ age) x d idle)) 0)
        (equal (car (s03-iterative-slot-registers engine age x d idle)) 1)))
  :hints (("Goal"
           :cases ((equal engine :root))
           :in-theory (e/d (s03-iterative-slot-registers s14-root-slot-state s14-div-slot-state
                            s14-root-work s14-div-work s14-root-answer s14-div-answer)
                           (s14-root-digits s14-div-digits))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-an-unselected-typed-idle-engine-has-zero-busy
  (implies (s03-typed-idle-engine-p engine words)
    (equal (car words) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-cold s14-div-cold car-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-core-issue-strobe-is-unshadowed-in-the-work-observer
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-core-pin "issue" observed-pre) (s03-head-contact "issue" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin s03-head-contact
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-no-combinational-issue-or-engine-rise-keeps-the-observed-launch-list-empty
  (implies (and (equal (s260-core-pin "issue" pre) 0)
                (or (equal (s260-pin '("core" "divider" . "busy_q") pre) 1)
                    (equal (s260-pin '("core" "divider" . "busy_q") post) 0))
                (or (equal (s260-pin '("core" "root" . "busy_q") pre) 1)
                    (equal (s260-pin '("core" "root" . "busy_q") post) 0)))
    (equal (s260-issued-computation pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-issued-computation s260-engine-launch
                                        (:e equal) (:e eql) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (other '(if (equal engine :root) :divider :root)))
    `(defthmd s03-the-released-iterative-hold-clock-does-not-report-a-new-engine-launch
       (implies (and (member-equal engine '(:root :divider)) (natp age) (<= 3 age) (< age 127)
                     (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                     (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                     (< pc 98) (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                     (equal (car pins) 1) (equal (s03-head-contact "cancel" ,pre) 0)
                     (s03-typed-idle-engine-p engine idle)
                     (s03-typed-idle-engine-p ,other (s03-iterative-engine-saved ,other prior))
                     (s03-iterative-slot-operand-domain-p engine x d)
                     (equal (s03-iterative-engine-saved engine prior)
                            (s03-iterative-slot-registers engine age x d idle)))
         (equal (s260-issued-computation ,observed-pre ,observed-post) nil))
       :hints (("Goal"
                :cases ((equal engine :root))
                :use (s03-a-released-iterative-clock-advances-the-selected-engine-and-holds-the-other-idle-engine
                      s03-the-work-observer-reads-both-engines-busy-bits-from-the-before-and-after-saved-states
                      (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                                 (pin pins))
                      (:instance s03-the-core-issue-strobe-is-unshadowed-in-the-work-observer (env ,env))
                      s03-the-scheduled-iterative-hold-cannot-raise-the-busy-bit
                      (:instance s03-an-unselected-typed-idle-engine-has-zero-busy
                                 (engine ,other) (words (s03-iterative-engine-saved ,other prior)))
                      (:instance s03-no-combinational-issue-or-engine-rise-keeps-the-observed-launch-list-empty
                                 (pre ,observed-pre) (post ,observed-post)))
                :in-theory (union-theories '(s03-iterative-clock-issue-operands-match-p member-equal
                                             (:e equal) (:e eql) (:e <))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
