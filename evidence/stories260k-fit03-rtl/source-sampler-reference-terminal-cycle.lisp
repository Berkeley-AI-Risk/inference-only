(in-package "SV")
(include-book "source-sampler-reference-terminal-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-core-observer-overlay-preserves-the-three-physical-tape-write-pins
  (and (not (svex-lookup (make-svar :name '("tape_ram" . "CEA")) *s03-extra-core-effect-probe-equations*))
       (not (svex-lookup (make-svar :name '("tape_ram" . "ADA")) *s03-extra-core-effect-probe-equations*))
       (not (svex-lookup (make-svar :name '("tape_ram" . "DI")) *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e svar) (:e svex-lookup)) (theory 'minimal-theory))))))

(local (defthmd s03-the-observer-tape-write-row-uses-the-unmodified-service-contacts
  (b* (((mv core-pre core-post) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-tape-row t core-pre core-post) (s260-tape-row t pre post)))
  :hints (("Goal"
           :use s03-the-core-observer-overlay-preserves-the-three-physical-tape-write-pins
           :in-theory (e/d (s03-core-effect-probe-pair s260-tape-row s260-pin svex-env-lookup-of-append
                            svex-env-boundp-of-svex-alist-eval mv-nth)
                           (svex-env-lookup svex-alist-eval svex-lookup s260-address-from-pins
                            s260-observed-lane s260-pin-word))
           :do-not-induct t))))

(local (defthmd s03-the-core-observation-tape-projection-is-its-measured-tape-write-row
  (equal (mv-nth 2 (s03-core-effect-observation core-pre core-post owner earlier-reads))
         (s260-tape-row t core-pre core-post))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-observation mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-source-and-work-clocks-report-the-same-score-write-disable
  (let ((env (s03-source-edge-environment prior pins common)))
    (implies (equal (s260-pin "score_write" (mv-nth 1 (s03-work-edge env))) 0)
      (equal (s03-sampler-observed-score-effects prior pins common owner) nil)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("score_write")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-sampler-observed-score-effects s03-configured-source-edge
                                        s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-terminal-input-probes-exclude-reset-clear-and-settings-events
  (implies (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                  (list 1 0 0 payload 9 511 seed-lo seed-hi lo hi))
    (and (equal (s260-pin "rst_n" pre) 1)
         (equal (s260-pin "clear" pre) 0)
         (equal (s260-pin "seed_write" pre) 0)
         (equal (s260-pin '("sampler" . "phase") pre) 9)
         (equal (s260-pin '("sampler" . "row") pre) 511)
         (equal (s03-observed-sampler-command-effects pre post edge) nil)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin s03-observed-sampler-command-effects
                            cons-equal car-cons cdr-cons)
                           (svex-env-lookup s03-sampler-effect-rng s260-pin-word))
           :do-not-induct t))))

(local (defthmd s03-matching-terminal-cdf-contacts-give-done-high-on-the-service-clock
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9)
                  (equal (s260-pin '("sampler" . "row") pre) 511))
      (equal (s260-pin "done" pre) 1)))
  :hints (("Goal"
           :use (s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token
                 (:instance s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-terminal-observer-without-other-actions-retains-sampler-then-tape
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre post) (s03-work-edge env))
       ((mv core-pre core-post) (s03-core-effect-probe-pair env pre post))
       (owner (car ghost))
       ((mv core & &) (s03-core-effect-observation core-pre core-post owner (cadr ghost)))
       ((mv & record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (and (equal core nil)
                  (equal (s260-pin "done" pre) 1)
                  (equal (s03-observed-sampler-command-effects pre post edge) nil)
                  (equal (s03-sampler-observed-score-effects prior pins common owner) nil))
      (and (equal (cadr record)
                  (append (s03-observed-sampler-phase-effects pre post owner)
                          (s260-effect-rows :write owner (s260-tape-row t pre post))))
           (equal ghost-next nil))))
  :hints (("Goal"
           :use ((:instance s03-the-observer-tape-write-row-uses-the-unmodified-service-contacts
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-trained-work-edge
                                        s03-the-core-observation-tape-projection-is-its-measured-tape-write-row
                                        s03-sampled-observer-next-ownership binary-append
                                        mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-sampler-cdf-contact-agreement-identifies-the-reference-phase
  (implies (s03-cdf-physical-fields-match-reference-p pre sampled)
    (equal (acl2::tp-get :phase sampled) :cross))
  :hints (("Goal"
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p) (theory 'minimal-theory))))))

(defthmd s03-the-terminal-source-service-record-has-the-ordered-effects-of-the-reference-cycle
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       (owner (acl2::tp-get :owner sampled))
       (length (len (acl2::tp-get :tape sampled)))
       ((mv & record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (and (equal (car pins) 1)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (equal (car ghost) owner)
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin "length" pre) length) (unsigned-byte-p 8 length)
                  (equal (acl2::tp-get :rng sampled) (list lo hi))
                  (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower)
                  (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 0 0 (4vec upper lower) 9 511 seed-lo seed-hi lo hi)))
      (and (equal (cadr record) (mv-nth 1 (acl2::ts-cycle pins edge rom sampled)))
           (equal ghost-next nil))))
  :hints (("Goal"
           :use ((:instance s03-the-live-source-terminal-clock-emits-the-reference-sampling-and-tape-effects
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-matching-terminal-cdf-contacts-give-done-high-on-the-service-clock
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-terminal-input-probes-exclude-reset-clear-and-settings-events
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins))) (payload (4vec upper lower)))
                 (:instance s03-the-source-and-work-clocks-report-the-same-score-write-disable
                            (common (s260-source-configuration)) (owner (car ghost)))
                 (:instance s03-the-parked-core-with-idle-iterative-engines-emits-no-core-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (owner (car ghost)) (earlier-reads (cadr ghost)))
                 s03-terminal-observer-without-other-actions-retains-sampler-then-tape
                 (:instance s03-sampler-cdf-contact-agreement-identifies-the-reference-phase
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance acl2::s03-active-released-reference-pin-clock-without-clear-emits-the-sampler-operations
                            (acl2::s sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom)))
           :in-theory (union-theories '(s03-trained-work-edge car-cons cdr-cons mv-nth
                                        (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
