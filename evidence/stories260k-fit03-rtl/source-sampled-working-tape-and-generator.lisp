(in-package "SV")
(include-book "source-sampled-pre-head-core-only-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-prefix-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-generator-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-working-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-token-position-in-a-hardware-sized-tape-fits-the-physical-address
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 128))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (make-event
  (b* ((pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (next '(mv-nth 0 (s03-configured-source-edge prior pins (s260-source-configuration))))
       (probe `(s03-saved-tape-matches-logical-tape-p-witness tape ,next)))
    `(defthmd s03-the-low-tape-write-port-preserves-the-matching-logical-prefix
       (implies (and (bitp (car pins)) (bitp (cadr pins))
                     (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs ,pre)) 0)
                     (<= (len tape) 128) (s03-saved-tape-matches-logical-tape-p tape prior))
         (s03-saved-tape-matches-logical-tape-p tape ,next))
       :hints (("Goal"
                :use ((:instance s03-a-token-position-in-a-hardware-sized-tape-fits-the-physical-address (probe ,probe))
                      (:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior) (probe ,probe))
                      (:instance stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls
                                 (probe ,probe)))
                :expand ((s03-saved-tape-matches-logical-tape-p tape ,next))
                :in-theory (theory 'minimal-theory)
                :do-not '(preprocess)
                :do-not-induct t))))))

(defthmd stories260k-fit03-a-released-working-clock-preserves-the-saved-tape-and-the-instantiated-seed-generator
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (tape (acl2::tp-get :tape sampled))
       (seed (s03-saved-seed-and-generator prior))
       ((mv reference & &) (acl2::ts-cycle pins edge rom sampled)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (natp pc) (< pc 99) (equal (car (s03-service-sampler-state prior)) 0)
                  (equal (car pins) 1) (bitp (cadr pins)) (equal (s03-head-contact "cancel" pre) 0)
                  (<= (len tape) 128) (s03-saved-tape-matches-logical-tape-p tape prior)
                  (s03-seed-word-tuple-defined-p seed)
                  (equal seed (append (acl2::ts-initial (acl2::tp-get :seed sampled))
                                      (acl2::tp-get :rng sampled)))
                  (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
      (and (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape reference) next)
           (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator next))
           (equal (s03-saved-seed-and-generator next)
                  (append (acl2::ts-initial (acl2::tp-get :seed reference)) (acl2::tp-get :rng reference))))))
  :hints (("Goal"
           :use ((:instance s03-the-released-working-core-before-score-retirement-has-only-core-work-ports-enabled)
                 (:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                            (common (s260-source-configuration)))
                 (:instance s03-the-low-tape-write-port-preserves-the-matching-logical-prefix (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)))
                 (:instance s03-on-a-released-idle-source-clock-the-physical-generator-saved-words-do-not-change
                            (common (s260-source-configuration)))
                 (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (acl2::pins pins) (acl2::s sampled) (acl2::edge edge) (acl2::rom rom) (acl2::field :tape))
                 (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (acl2::pins pins) (acl2::s sampled) (acl2::edge edge) (acl2::rom rom) (acl2::field :seed))
                 (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (acl2::pins pins) (acl2::s sampled) (acl2::edge edge) (acl2::rom rom) (acl2::field :rng)))
           :in-theory (union-theories '(s03-released-clock-has-only-core-work-p s03-trained-work-edge
                                        car-cons (:e equal) (:e bitp) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
