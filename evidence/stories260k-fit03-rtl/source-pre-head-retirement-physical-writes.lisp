(in-package "SV")
(include-book "source-pre-head-retirement-read-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-retirement-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-no-engine-can-launch-if-the-retirement-issue-and-post-busy-pins-are-zero
  (implies (and (equal (s260-core-pin "issue" pre) 0)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0))
    (equal (s260-issued-computation pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-issued-computation s260-engine-launch
                                        (:e equal) (:e not) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-measured-retirement-observer-reports-exactly-the-core-write-rows
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post)))
    (implies (and (member-equal age '(7 127))
                  (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age))
                  (equal (s260-pin '("core" "divider" . "busy_q") observed-post) 0)
                  (equal (s260-pin '("core" "root" . "busy_q") observed-post) 0))
      (equal (s03-core-effect-observation observed-pre observed-post owner earlier-reads)
             (mv (s260-effect-rows :write owner (s03-measured-core-write-rows observed-pre observed-post))
                 nil (s260-tape-row t observed-pre observed-post)))))
  :hints (("Goal"
           :use (s03-the-observer-sees-no-memory-read-or-combinational-issue-enable-at-retirement
                 (:instance s03-zero-retirement-read-and-issue-gates-produce-no-read-rows-and-no-combinational-issue
                            (pre (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                          (mv-nth 2 (s03-work-edge env))))))
                 (:instance s03-no-engine-can-launch-if-the-retirement-issue-and-post-busy-pins-are-zero
                            (pre (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                          (mv-nth 2 (s03-work-edge env))))))
                 (:instance s03-a-raw-observer-clock-without-reads-or-launches-reports-only-the-measured-core-writes
                            (pre (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                          (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
