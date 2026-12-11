(in-package "SV")
(include-book "source-sampled-step-related-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-generator-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-idle-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(local (defthmd s03-a-started-step-tape-position-is-a-valid-hardware-address
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 128))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-low-tape-port-keeps-the-saved-logical-prefix-at-step-launch
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-trained-work-edge prior pin))
       ((mv next & &) (s03-configured-source-edge prior pin common)))
    (implies (and (bitp (car pin)) (bitp (cadr pin))
                  (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre)) 0)
                  (<= (len tape) 128) (s03-saved-tape-matches-logical-tape-p tape prior))
      (s03-saved-tape-matches-logical-tape-p tape next)))
  :hints (("Goal"
           :use ((:instance s03-a-started-step-tape-position-is-a-valid-hardware-address
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))))
                 (:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))))
                 (:instance stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls
                            (pins pin) (probe (s03-saved-tape-matches-logical-tape-p-witness
                                             tape (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration)))))))
           :expand ((s03-saved-tape-matches-logical-tape-p tape
                     (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-the-step-tape-write-enable-is-the-measured-physical-cea
  (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre))
         (s260-pin '("tape_ram" . "CEA") pre))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-tape-primitive-inputs s03-measured-paths s260-pin
                            pairlis$ svex-env-lookup-of-cons-split)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-step-quiet-vector-zeroes-the-three-sampler-strobes-and-the-tape-enable
  (implies (equal (s03-measured-paths *s03-step-launch-quiet-paths* pre)
                  (repeat (len *s03-step-launch-quiet-paths*) 0))
    (and (equal (s260-pin "clear" pre) 0)
         (equal (s260-pin "seed_write" pre) 0)
         (equal (s260-pin "score_write" pre) 0)
         (equal (s260-pin '("sampler" . "phase") pre) 0)
         (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre)) 0)))
  :hints (("Goal"
           :use (s03-the-step-tape-write-enable-is-the-measured-physical-cea
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-step-launch-quiet-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path "clear") (paths *s03-step-launch-quiet-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path "seed_write") (paths *s03-step-launch-quiet-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path "score_write") (paths *s03-step-launch-quiet-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("sampler" . "phase")) (paths *s03-step-launch-quiet-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("tape_ram" . "CEA")) (paths *s03-step-launch-quiet-paths*) (sample pre)))
           :in-theory (union-theories '((:e member-equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-configured-sampler-strobes-agree-with-the-extended-work-observer
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv & pre &) (s03-configured-source-edge prior pin common))
       ((mv & work-pre &) (s03-work-edge env)))
    (and (equal (svex-env-lookup "rst_n" pre) (s260-pin "rst_n" work-pre))
         (equal (svex-env-lookup "clear" pre) (s260-pin "clear" work-pre))
         (equal (svex-env-lookup "seed_write" pre) (s260-pin "seed_write" work-pre))
         (equal (svex-env-lookup "score_write" pre) (s260-pin "score_write" work-pre))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "clear" "seed_write" "score_write"))
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin
                                        car-cons cdr-cons cons-equal (:e endp) (:e svar)
                                        (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work))
       (cfg `(s03-configured-source-edge prior pin ,common))
       (next `(mv-nth 0 ,cfg))
       (tape '(acl2::tp-get :tape reference)))
    `(defthmd stories260k-fit03-a-measured-accepted-step-launch-keeps-the-physical-tape-and-all-sampler-words
       (implies (and (s03-related-step-launch-entry-p prior ghost reference cursor ,rom)
                     (equal (car pin) 1) (bitp (cadr pin))
                     (s03-idle-core-accepts-the-measured-launch-p ,pre))
         (and (s03-saved-tape-matches-logical-tape-p ,tape ,next)
              (equal (s03-service-sampler-state ,next) (s03-service-sampler-state prior))
              (equal (s03-saved-seed-and-generator ,next) (s03-saved-seed-and-generator prior))))
       :hints (("Goal"
                :use ((:instance s03-an-accepted-core-launch-has-the-service-start-pin-high (env ,env))
                      (:instance s03-an-accepted-step-launch-has-no-pre-edge-core-sampler-or-tape-work (env ,env))
                      (:instance s03-the-step-quiet-vector-zeroes-the-three-sampler-strobes-and-the-tape-enable (pre ,pre))
                      (:instance s03-a-low-tape-port-keeps-the-saved-logical-prefix-at-step-launch (tape ,tape))
                      (:instance s03-the-work-clock-measures-the-binary-reset-input (pins pin) (common ,common))
                      (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin) (common ,common))
                      (:instance s03-on-a-released-idle-source-clock-the-physical-generator-saved-words-do-not-change
                                 (pins pin) (common ,common))
                      (:instance stories260k-fit03-a-released-physical-idle-sampler-with-both-writes-disabled-preserves-all-its-saved-words
                                 (pins pin) (common ,common))
                      s03-the-configured-sampler-strobes-agree-with-the-extended-work-observer)
                :in-theory (union-theories '(s03-related-step-launch-entry-p s03-sampled-parked-command-state-p
                                             s03-service-command-state-matches-reference-p
                                             s03-trained-work-edge (:e bitp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
