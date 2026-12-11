(in-package "SV")
(include-book "source-sampled-live-phase-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-first-effect-of-two-consecutive-lists-comes-from-the-first-nonempty-list
  (equal (caar (append first rest)) (if (consp first) (caar first) (caar rest)))
  :hints (("Goal"
           :expand ((append first rest))
           :in-theory (union-theories '(binary-append car-cons cdr-cons endp)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-first-ordinary-memory-effect-has-its-read-or-write-tag
  (equal (caar (s260-effect-rows kind owner rows)) (and (consp rows) kind))
  :hints (("Goal"
           :expand ((s260-effect-rows kind owner rows))
           :in-theory (union-theories '(car-cons cdr-cons endp) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-first-ordinary-issue-effect-has-the-issue-tag
  (equal (caar (s260-issue-events classes owner op args dst)) (and (consp classes) :issue))
  :hints (("Goal"
           :expand ((s260-issue-events classes owner op args dst))
           :in-theory (union-theories '(car-cons cdr-cons endp) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-neither-the-core-nor-the-sampler-observations-start-with-a-clear-marker
  (and (not (equal (caar (mv-nth 0 (s03-core-effect-observation pre post owner reads))) :invalidate))
       (not (equal (caar (s03-sampler-observed-score-effects prior pin common owner)) :invalidate))
       (not (equal (caar (s03-observed-sampler-phase-effects pre post owner)) :invalidate))
       (not (equal (caar (s260-effect-rows :write owner tape)) :invalidate)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-observation s03-sampler-observed-score-effects
                                        s03-observed-sampler-phase-effects
                                        s03-the-first-ordinary-memory-effect-has-its-read-or-write-tag
                                        s03-the-first-ordinary-issue-effect-has-the-issue-tag
                                        s03-the-first-effect-of-two-consecutive-lists-comes-from-the-first-nonempty-list
                                        mv-nth car-cons cdr-cons endp (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-first-invalidation-marker-in-the-source-record-requires-the-physical-clear-pin
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       ((mv & record &) (s03-observe-sampled-source-edge prior pin edge ghost)))
    (implies (equal (caar (cadr record)) :invalidate)
      (equal (s260-pin "clear" pre) 1)))
  :hints (("Goal"
           :use ((:instance s03-neither-the-core-nor-the-sampler-observations-start-with-a-clear-marker
                            (owner (car ghost)) (reads (cadr ghost))
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                            (s03-source-edge-environment prior pin (s260-source-configuration))
                                            (mv-nth 1 (s03-trained-work-edge prior pin))
                                            (mv-nth 2 (s03-trained-work-edge prior pin)))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin (s260-source-configuration))
                                             (mv-nth 1 (s03-trained-work-edge prior pin))
                                             (mv-nth 2 (s03-trained-work-edge prior pin)))))
                            (common (s260-source-configuration)))
                 (:instance s03-neither-the-core-nor-the-sampler-observations-start-with-a-clear-marker
                            (owner (car ghost)) (reads (cadr ghost))
                            (pre (mv-nth 1 (s03-trained-work-edge prior pin)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pin)))
                            (common (s260-source-configuration))
                            (tape (mv-nth 2 (s03-core-effect-observation
                                             (mv-nth 0 (s03-core-effect-probe-pair
                                                        (s03-source-edge-environment prior pin (s260-source-configuration))
                                                        (mv-nth 1 (s03-trained-work-edge prior pin))
                                                        (mv-nth 2 (s03-trained-work-edge prior pin))))
                                             (mv-nth 1 (s03-core-effect-probe-pair
                                                        (s03-source-edge-environment prior pin (s260-source-configuration))
                                                        (mv-nth 1 (s03-trained-work-edge prior pin))
                                                        (mv-nth 2 (s03-trained-work-edge prior pin))))
                                             (car ghost) (cadr ghost))))))
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-observed-sampler-command-effects
                                        s03-trained-work-edge s03-the-first-effect-of-two-consecutive-lists-comes-from-the-first-nonempty-list
                                        s03-the-first-ordinary-memory-effect-has-its-read-or-write-tag
                                        binary-append car-cons cdr-cons (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-a-matching-released-clear-record-establishes-that-the-actual-clear-pin-was-high
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((mv & pre &) (s03-trained-work-edge prior pin)))
    (implies (and (equal (car pin) 1) (not (acl2::tp-get :tx reference))
                  (acl2::s03-sampled-reference-receives-clear-p reference)
                  (s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost rom reference))
      (equal (s260-pin "clear" pre) 1)))
  :hints (("Goal"
           :use (s03-a-first-invalidation-marker-in-the-source-record-requires-the-physical-clear-pin
                 (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                            (sampled reference))
                 (:instance acl2::s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                            (acl2::pins pin) (acl2::edge edge) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::sampled reference)))
           :in-theory (union-theories '(s03-trained-work-edge s03-sampled-clock-record-agrees-p
                                        acl2::tp-v2-effects-okp acl2::tp-v2-read-batch-p
                                        mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
