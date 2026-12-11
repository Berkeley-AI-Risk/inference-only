(in-package "SV")
(include-book "source-sampled-pre-head-first-fetch-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-clear-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-working-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd stories260k-fit03-an-uncancelled-working-service-clock-keeps-the-reference-owner
  (b* ((common (s260-source-configuration))
       ((mv & configured &) (s03-configured-source-edge prior pin common))
       ((mv & & ghost-next) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv reference-next & &) (acl2::ts-cycle pin edge rom sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (receiver (s03-receiver-state prior)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (natp pc) (< pc 99) (equal (car (s03-service-sampler-state prior)) 0)
                  (equal (car pin) 1) (consp (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (equal (car ghost) (acl2::tp-get :owner sampled))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length 1 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait)))
      (equal (car ghost-next) (acl2::tp-get :owner reference-next))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                            (pins pin) (common (s260-source-configuration)) (core-busy 1) (sampler-busy 0) (done 0))
                 (:instance s03-the-released-working-core-before-score-retirement-has-only-core-work-ports-enabled
                            (pins pin))
                 (:instance s03-a-working-packet-header-gives-the-owner-logic-its-busy-and-done-inputs
                            (partial (acl2::tp-get :partial sampled)) (wait physical-wait)
                            (length (len (acl2::tp-get :tape sampled))))
                 (:instance s03-the-active-service-observer-keeps-the-owner-and-saves-the-measured-read-list (pins pin))
                 (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (acl2::pins pin) (acl2::s sampled) (acl2::field :owner) (acl2::edge edge) (acl2::rom rom)))
           :in-theory (union-theories '(s03-released-clock-has-only-core-work-p car-cons
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
