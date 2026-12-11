(in-package "SV")
(include-book "source-sampled-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-idle-core-overlay-leaves-all-tape-write-probes-at-their-base-values
  (and (not (svex-lookup (make-svar :name '("tape_ram" . "CEA")) *s03-extra-core-effect-probe-equations*))
       (not (svex-lookup (make-svar :name '("tape_ram" . "ADA")) *s03-extra-core-effect-probe-equations*))
       (not (svex-lookup (make-svar :name '("tape_ram" . "DI")) *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e svar) (:e svex-lookup)) (theory 'minimal-theory))))))

(defthmd s03-the-core-observer-tape-write-row-is-the-original-service-tape-write-row
  (b* (((mv core-pre core-post) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-tape-row t core-pre core-post) (s260-tape-row t pre post)))
  :hints (("Goal"
           :use s03-the-idle-core-overlay-leaves-all-tape-write-probes-at-their-base-values
           :in-theory (e/d (s03-core-effect-probe-pair s260-tape-row s260-pin svex-env-lookup-of-append
                            svex-env-boundp-of-svex-alist-eval mv-nth)
                           (svex-env-lookup svex-alist-eval svex-lookup s260-address-from-pins
                            s260-observed-lane s260-pin-word))
           :do-not-induct t)))

(local (defthmd s03-a-zero-measured-score-write-disables-the-physical-score-events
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

(local (defthmd s03-a-released-idle-sampler-has-no-current-phase-events
  (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                (equal (s260-pin '("sampler" . "phase") pre) 0))
    (equal (s03-observed-sampler-phase-effects pre post owner) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-phase-effects s03-sampler-effect-word
                                        (:e s260-pin-word) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-parked-idle-source-clock-record-contains-only-command-and-tape-write-effects
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (and (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0) (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 0))
      (equal (cadr record) (append (s03-observed-sampler-command-effects pre post edge)
                                   (s260-effect-rows :write edge (s260-tape-row t pre post))))))
  :hints (("Goal"
           :use ((:instance s03-the-parked-core-with-idle-iterative-engines-emits-no-core-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (owner (car ghost)) (earlier-reads (cadr ghost)))
                 (:instance s03-a-zero-measured-score-write-disables-the-physical-score-events
                            (common (s260-source-configuration)) (owner (car ghost)))
                 (:instance s03-a-released-idle-sampler-has-no-current-phase-events
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins))) (owner (car ghost)))
                 (:instance s03-the-core-observer-tape-write-row-is-the-original-service-tape-write-row
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-trained-work-edge
                                        binary-append mv-nth car-cons cdr-cons (:e endp) (:e zp)
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
