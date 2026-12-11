(in-package "SV")
(include-book "source-step-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-idle-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-core-start-port-really-is-the-service-start-contact
  (s03-pre-probe-cut-p '("start") '("start") '(("core" . "start")) '("start"))
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-start-port-receives-the-service-command
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-head-contact "start" pre) (svex-env-lookup "start" pre)))
  :hints (("Goal"
           :use (s03-the-core-start-port-really-is-the-service-start-contact
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals '("start")) (inputs '("start"))
                            (outputs '(("core" . "start"))) (expressions '("start"))))
           :in-theory (e/d (s03-measured-paths s03-head-contact svexlist-eval svex-eval
                            svex-kind svex-var->name svex-env-lookup-of-cons-split)
                           (s03-work-edge svex-env-lookup svex-env-fix))))))

(local (defthmd s03-the-step-launch-selectors-are-derived-from-the-physical-parsed-command
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-measured-valid-step-contact-p pre crc wait length winner)
                  (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 0 1 0 0 0 #xc1))
                  (equal (s03-measured-paths *s03-running-head-service-gate-observations* pre)
                         (s03-measured-paths *s03-running-head-service-gate-paths* pre))
                  (equal (s03-measured-paths *s03-idle-combinational-paths* pre) '(0 0 0 0 0))
                  (equal (s03-head-contact "start" pre) (svex-env-lookup "start" pre)))
      (s03-idle-core-accepts-the-measured-launch-p pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-valid-step-contact-p s03-idle-core-accepts-the-measured-launch-p
                            s03-measured-paths s03-head-contact s260-child-paths)
                           (s03-work-edge svex-env-lookup svex-env-fix))))))

(local (defthmd s03-a-valid-step-at-the-measured-crc-finds-an-idle-physical-core
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-measured-valid-step-contact-p pre crc wait length winner)
                  (equal (s03-measured-paths *s03-running-head-service-gate-observations* pre)
                         (s03-measured-paths *s03-running-head-service-gate-paths* pre)))
      (equal (s03-head-contact "busy" pre) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-valid-step-contact-p s03-measured-paths s03-head-contact)
                           (s03-work-edge svex-env-lookup svex-env-fix))))))

(defthm stories260k-fit03-a-physical-idle-step-crc-launches-the-source-core-at-the-cached-tape-position
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (s03-measured-valid-step-contact-p (mv-nth 1 (s03-source-edge env)) crc wait length winner)
                  (equal (s03-measured-paths *s03-launch-position-inputs* pre) (list cached length))
                  (unsigned-byte-p 7 cached) (unsigned-byte-p 8 length) (< cached length) (<= length 128))
      (equal (s03-physical-core-launch-cursor next) (list 1 0 0 0 0 0 cached (1- length) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (env (s03-source-edge-environment prior pins common)) (paths *s03-packet-inputs*))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (env (s03-source-edge-environment prior pins common)) (paths *s03-packet-output-paths*))
                 (:instance stories260k-fit03-the-measured-valid-idle-step-crc-launches-the-core-without-an-immediate-reply
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-valid-step-at-the-measured-crc-finds-an-idle-physical-core
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-an-idle-core-suppresses-live-issue-store-and-both-faults-on-the-physical-edge
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-measured-start-port-receives-the-service-command (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-step-launch-selectors-are-derived-from-the-physical-parsed-command
                            (env (s03-source-edge-environment prior pins common)))
                 stories260k-fit03-the-source-core-launch-starts-at-the-cached-count-and-stops-at-the-last-tape-position)
           :in-theory (union-theories '(s03-measured-valid-step-contact-p (:e s03-known-measured-paths-p) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
