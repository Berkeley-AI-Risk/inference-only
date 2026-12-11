(in-package "SV")
(include-book "source-sampled-head-observer-overlay"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-clear-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-clear-observer-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defconst *s03-clear-base-observer-controls*
  '(("core" . "pc") ("core" . "op") ("core" . "multiply") ("core" . "issue")
    ("core" . "logit_we") ("core" . "logit_wa") ("core" . "arg0") ("core" . "result")
    ("tape_ram" . "CEA"))))

(local (defthmd s03-the-extended-clear-observer-does-not-shadow-access-gates-or-copy-controls
  (and (not (intersectp-equal (s03-output-keys *s03-head-clear-unrelated-access-paths*)
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
       (not (intersectp-equal (s03-output-keys *s03-clear-base-observer-controls*)
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*))))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-clear-overlay-keeps-all-disabled-access-gates
  (implies (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre)
    (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths*
                                 (mv-nth 0 (s03-core-effect-probe-pair env pre post))))
  :hints (("Goal"
           :use (s03-the-extended-clear-observer-does-not-shadow-access-gates-or-copy-controls
                 (:instance s03-the-core-observer-keeps-work-ports-outside-its-extra-probe-inventory
                            (paths *s03-head-clear-unrelated-access-paths*))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-head-clear-unrelated-access-paths*) (sample pre))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-head-clear-unrelated-access-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env pre post)))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-clear-overlay-carries-the-copy-controls-and-tape-write-gate
  (let ((observed-pre (mv-nth 0 (s03-core-effect-probe-pair env pre post))))
    (and (equal (s260-core-pin "pc" observed-pre) (s03-head-contact "pc" pre))
         (equal (s260-core-pin "op" observed-pre) (s03-head-contact "op" pre))
         (equal (s260-core-pin "multiply" observed-pre) (s03-head-contact "multiply" pre))
         (equal (s260-core-pin "issue" observed-pre) (s03-head-contact "issue" pre))
         (equal (s260-core-pin "logit_we" observed-pre) (s03-head-contact "logit_we" pre))
         (equal (s260-core-pin "logit_wa" observed-pre) (s03-head-contact "logit_wa" pre))
         (equal (s260-core-pin "arg0" observed-pre) (s03-head-contact "arg0" pre))
         (equal (s260-core-pin "result" observed-pre) (s03-head-contact "result" pre))
         (equal (s260-pin '("tape_ram" . "CEA") observed-pre) (s260-pin '("tape_ram" . "CEA") pre))))
  :hints (("Goal"
           :use (s03-the-extended-clear-observer-does-not-shadow-access-gates-or-copy-controls
                 (:instance s03-the-core-observer-keeps-work-ports-outside-its-extra-probe-inventory
                            (paths *s03-clear-base-observer-controls*)))
           :in-theory (union-theories '(s03-measured-paths s260-core-pin s260-pin s03-head-contact
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (overlay `(s03-core-effect-probe-pair ,env ,pre ,post)))
    `(defthmd stories260k-fit03-a-released-configured-clear-clock-reports-only-its-exact-copy-issue-or-zero-logit-write
       (implies (and (equal (car pins) 1) (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                     (equal (s03-core-saved-fault prior) 0)
                     (s03-released-head-state-p ,pre 98 age row 0)
                     (unsigned-byte-p 3 age) (unsigned-byte-p 9 row)
                     (implies (equal age 7) (equal (s03-head-contact "simple_value" ,pre) 0))
                     (equal (s260-pin '("tape_ram" . "CEA") ,pre) 0)
                     (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                     (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
         (equal (s03-observed-core-edge prior pins owner earlier-reads)
                (mv (mv-nth 0 (s03-work-edge ,env))
                    (cond ((equal age 2) (list (list :issue owner :copy '((:immediate 0)) (list :logit row))))
                          ((equal age 7) (list (list :write owner (list :logit row) 0)))
                          (t nil))
                    nil nil)))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-a-released-clear-clock-exposes-only-its-immediate-issue-and-selected-zero-retirement-contacts
                                 (env ,env))
                      (:instance s03-the-released-head-observer-measures-both-iterative-engines-idle-before-and-after-the-clock
                                 (common ,common))
                      (:instance s03-the-clear-overlay-keeps-all-disabled-access-gates (env ,env) (pre ,pre) (post ,post))
                      (:instance s03-the-clear-overlay-carries-the-copy-controls-and-tape-write-gate (env ,env) (pre ,pre) (post ,post))
                      (:instance s03-the-observer-of-the-clear-copy-exposes-the-ordered-immediate-issue-and-zero-logit-write
                                 (pre (mv-nth 0 ,overlay)) (post (mv-nth 1 ,overlay))))
                :in-theory (union-theories '(s03-observed-core-edge s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p
                                             unsigned-byte-p integer-range-p natp (:e bitp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
