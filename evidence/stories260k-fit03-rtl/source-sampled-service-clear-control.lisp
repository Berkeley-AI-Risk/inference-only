(in-package "SV")
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-packet-observation-keeps-the-measured-clear-output
  (equal (nth 1 (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre)))
         (s260-pin "clear" pre))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observable-effects s03-measured-paths s260-pin
                                        take nth binary-append endp car-cons cdr-cons
                                        (:e svar) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-reference-packet-command-clear-output-is-the-reference-cancellation-test
  (equal (nth 1 (s03-reference-packet-command-effects packet length core-busy sampler-busy done winner))
         (if (acl2::s03-sampled-reference-clear-frame-p packet) 1 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects acl2::s03-sampled-reference-clear-frame-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-checked-clear-packet-observation-also-measures-core-cancel
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-head-contact "cancel" pre) (s260-pin "clear" pre)))
  :hints (("Goal"
           :use (s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts)
           :in-theory (union-theories '(s03-measured-paths s03-head-contact s260-pin
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-configured-and-work-snapshots-preserve-the-packet-observation
  (equal (s03-measured-paths *s03-packet-output-paths*
                            (mv-nth 1 (s03-configured-source-edge prior pins common)))
         (s03-measured-paths *s03-packet-output-paths*
                            (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*)
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(defthmd stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (reference-wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (clear (if (acl2::s03-sampled-reference-receives-clear-p sampled) 1 0)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length core-busy sampler-busy done winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait reference-wait)))
      (and (equal (s260-pin "clear" pre) clear)
           (equal (s03-head-contact "cancel" pre) clear))))
  :hints (("Goal"
           :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                            (partial (acl2::tp-get :partial sampled)) (reference-wait (acl2::tp-get :wait sampled))
                            (length (len (acl2::tp-get :tape sampled))))
                 s03-the-configured-and-work-snapshots-preserve-the-packet-observation
                 (:instance s03-the-packet-observation-keeps-the-measured-clear-output
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-reference-packet-command-clear-output-is-the-reference-cancellation-test
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                               (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))
                            (length (len (acl2::tp-get :tape sampled))))
                 (:instance s03-a-checked-clear-packet-observation-also-measures-core-cancel
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(acl2::s03-sampled-reference-receives-clear-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
