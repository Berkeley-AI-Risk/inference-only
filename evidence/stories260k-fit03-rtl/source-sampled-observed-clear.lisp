(in-package "SV")
(include-book "source-packet-from-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-clear-observable-reads-the-same-pin-before-and-after-packet-normalization
  (equal (cadr (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* obs)))
         (s260-pin "clear" obs))
  :hints (("Goal"
           :in-theory (e/d (s03-packet-observable-effects s03-measured-paths s260-pin take nth)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-reference-packet-effects-take-the-same-clear-case-as-sampled-dispatch
  (equal (cadr (s03-reference-packet-command-effects packet length core-busy sampler-busy done winner))
         (if (acl2::s03-sampled-reference-clear-frame-p packet) 1 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects
                                        acl2::s03-sampled-reference-clear-frame-p
                                        car-cons cdr-cons (:e equal) (:e eql) (:e eq))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-observed-clear-pin-agrees-with-the-command-from-the-reference-receiver
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (configured (mv-nth 1 (s03-configured-source-edge prior pins common)))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial wait length core-busy sampler-busy done winner))
      (equal (s260-pin "clear" pre)
             (if (acl2::s03-sampled-reference-receives-clear-p sampled) 1 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-physical-packet-clock-uses-the-command-from-the-actual-uart-byte
                            (partial (acl2::tp-get :partial sampled)) (wait (acl2::tp-get :wait sampled)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-clear-observable-reads-the-same-pin-before-and-after-packet-normalization
                            (obs (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-reference-packet-effects-take-the-same-clear-case-as-sampled-dispatch
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                                             (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))))
           :in-theory (union-theories '(s03-configured-source-edge acl2::s03-sampled-reference-receives-clear-p
                                        (:e s03-known-measured-paths-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
