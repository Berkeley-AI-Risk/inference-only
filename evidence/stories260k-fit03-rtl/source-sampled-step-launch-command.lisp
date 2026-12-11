(in-package "SV")
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-idle-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-step-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defconst *s03-launch-service-contacts* '("rst_n" "clear" "start" "core_busy")))
(local (defconst *s03-launch-core-contacts*
  (s260-child-paths '("core") '("rst_n" "cancel" "start" "busy"))))

(local (defthmd s03-launch-detection-reads-the-same-four-contacts-in-the-service-and-core
  (equal (s03-measured-paths *s03-launch-core-contacts* (mv-nth 1 (s03-work-edge env)))
         (s03-measured-paths *s03-launch-service-contacts* (mv-nth 1 (s03-work-edge env))))
  :hints (("Goal"
           :use ((:instance s03-core-probe-miters-denote
                            (xs (s03-work-low-equations *s03-launch-core-contacts*))
                            (ys (s03-work-low-equations *s03-launch-service-contacts*)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-launch-core-contacts*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-launch-service-contacts*)))
           :in-theory (union-theories '((:e s03-work-low-equations)
                                        (:e s03-core-probe-miters-pass-p) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-reference-step-frame-at-occupied-idle-tape-selects-only-start
  (implies (and (consp packet) (not (equal (cadr packet) 3))
                (equal (acl2::tp-kind packet) 1) (equal (acl2::tp-token packet) 0)
                (< 0 length) (<= length 128))
    (equal (s03-reference-packet-command-effects packet length 0 0 0 winner)
           '(0 0 0 1 0 0 nil nil)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects (:e equal) (:e eq))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-matching-the-accepted-step-actions-yields-the-physical-start-and-clear-pins
  (implies (equal (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))
                  '(0 0 0 1 0 0 nil nil))
    (and (equal (s260-pin "start" pre) 1)
         (equal (s260-pin "clear" pre) 0)
         (equal (s260-pin "respond" pre) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-packet-observable-effects s03-measured-paths s260-pin nth take
                            acl2::binary-append car-cons cdr-cons cons-equal)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-idle-core-launch-vector-uses-the-four-wires-and-zero-idle-faults
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-measured-paths *s03-launch-service-contacts* pre) '(1 0 1 0))
      (s03-idle-core-accepts-the-measured-launch-p pre)))
  :hints (("Goal"
           :use (s03-launch-detection-reads-the-same-four-contacts-in-the-service-and-core
                 stories260k-fit03-an-idle-core-suppresses-live-issue-store-and-both-faults-on-the-physical-edge)
           :in-theory (e/d (s03-idle-core-accepts-the-measured-launch-p s03-measured-paths s03-head-contact
                            cons-equal car-cons cdr-cons (:e s260-child-paths))
                           (svex-env-lookup s03-work-edge))
           :do-not-induct t))))

(defthmd s03-the-released-source-step-request-launches-the-idle-core-without-a-reply
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (reference-wait (acl2::tp-get :wait sampled)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length 0 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait reference-wait))
                  (< 0 length) (<= length 128)
                  (acl2::s03-sampled-reference-receives-step-p sampled))
      (and (s03-idle-core-accepts-the-measured-launch-p pre)
           (equal (s260-pin "respond" pre) 0))))
  :hints (("Goal"
           :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                            (partial (acl2::tp-get :partial sampled))
                            (reference-wait (acl2::tp-get :wait sampled)) (core-busy 0) (sampler-busy 0) (done 0))
                 (:instance s03-a-reference-step-frame-at-occupied-idle-tape-selects-only-start
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                 (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled)))))
                 (:instance s03-matching-the-accepted-step-actions-yields-the-physical-start-and-clear-pins
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-idle-core-launch-vector-uses-the-four-wires-and-zero-idle-faults
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-launch-service-contacts*) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge acl2::s03-sampled-reference-receives-step-p
                                        s03-physical-packet-header-state-p s03-measured-paths s260-pin
                                        cons-equal car-cons cdr-cons (:e equal) (:e endp) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
