(in-package "SV")
(include-book "source-sampled-idle-record-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-zero-control-strobes-during-a-released-sampler-clock-emit-no-command-effect
  (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                (equal (s260-pin "seed_write" pre) 0))
    (equal (s03-observed-sampler-command-effects pre post edge) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-command-effects binary-append
                                        (:e endp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-zero-tape-write-gate-during-sampling-emits-no-tape-row
  (implies (equal (s260-pin '("tape_ram" . "CEA") pre) 0)
    (equal (s260-tape-row t pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s260-observed-lane (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-no-score-write-during-sampling-means-no-score-event
  (let ((env (s03-source-edge-environment prior pins common)))
    (implies (equal (s260-pin "score_write" (mv-nth 1 (s03-work-edge env))) 0)
      (equal (s03-sampler-observed-score-effects prior pins common owner) nil)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("score_write")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-sampler-observed-score-effects s03-configured-source-edge
                                        s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-observed-sampler-phase-events-are-unchanged-by-an-empty-tail
  (equal (append (s03-observed-sampler-phase-effects pre post owner) nil)
         (s03-observed-sampler-phase-effects pre post owner))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-phase-effects binary-append
                                        car-cons cdr-cons (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-preterminal-sampler-record-has-only-the-measured-phase-effects
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv & record after) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (and (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0) (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin "seed_write" pre) 0)
                  (equal (s260-pin '("tape_ram" . "CEA") pre) 0)
                  (equal (s260-pin "core_busy" post) 0))
      (and (equal (cadr record) (s03-observed-sampler-phase-effects pre post (car ghost)))
           (equal (car after) (car ghost)))))
  :hints (("Goal"
           :use ((:instance s03-the-parked-core-with-idle-iterative-engines-emits-no-core-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (owner (car ghost)) (earlier-reads (cadr ghost)))
                 (:instance s03-no-score-write-during-sampling-means-no-score-event
                            (common (s260-source-configuration)) (owner (car ghost)))
                 (:instance s03-zero-control-strobes-during-a-released-sampler-clock-emit-no-command-effect
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins))))
                 (:instance s03-a-zero-tape-write-gate-during-sampling-emits-no-tape-row
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins))))
                 (:instance s03-the-core-observer-tape-write-row-is-the-original-service-tape-write-row
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-trained-work-edge
                                        s03-sampled-observer-next-ownership s260-effect-rows
                                        s03-the-observed-sampler-phase-events-are-unchanged-by-an-empty-tail
                                        binary-append mv-nth car-cons cdr-cons (:e endp) (:e zp)
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
