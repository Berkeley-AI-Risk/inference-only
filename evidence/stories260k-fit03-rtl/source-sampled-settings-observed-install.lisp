(in-package "SV")
(include-book "source-sampled-settings-idle-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-settings-generator-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-record-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-two-rails-of-the-saved-sampler-row-have-nine-bits
  (implies (s03-typed-sampler-registers-p saved)
    (and (unsigned-byte-p 9 (4vec->upper (cadr saved)))
         (unsigned-byte-p 9 (4vec->lower (cadr saved)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-sampler-registers-p car-cons cdr-cons
                                        (:e endp))
                                      (theory 'minimal-theory))
           :expand ((s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved)
                    (s03-four-state-words-fit-the-declared-widths-p
                     (cdr *s03-sampler-storage*) (cdr saved)))
           :do-not-induct t))))

(local (defthmd s03-the-second-sampler-observation-is-the-row-port
  (equal (cadr (s03-measured-paths *s03-sampler-register-observation-paths* sample))
         (s260-pin '("sampler" . "row") sample))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons
                                        (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-source-sampler-row-contact-has-two-nine-bit-rails
  (let ((row (s260-pin '("sampler" . "row")
                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
    (and (unsigned-byte-p 9 (4vec->upper row)) (unsigned-byte-p 9 (4vec->lower row))))
  :hints (("Goal"
           :use (stories260k-fit03-the-sampler-effect-observer-reads-the-exact-saved-registers-before-and-after-the-edge
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (env prior) (saved nil) (inputs nil) (rom nil))
                 (:instance s03-the-two-rails-of-the-saved-sampler-row-have-nine-bits
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-the-second-sampler-observation-is-the-row-port
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-a-disabled-tape-write-contact-produces-no-tape-write-row
  (implies (equal (s260-pin '("tape_ram" . "CEA") pre) 0)
    (equal (s260-tape-row t pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s260-observed-lane (:e cons) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-a-parked-source-clock-with-the-settings-strobe-installs-the-seed-and-records-only-the-update
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv next record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv & pre &) (s03-work-edge env))
       (seed (s260-pin "pending_seed" pre))
       (initial (acl2::ts-initial seed)))
    (implies (and (equal (car pins) 1)
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (s260-pin "seed_write" pre) 1)
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
                  (unsigned-byte-p 128 seed))
      (and (equal (s03-saved-seed-and-generator next) (append initial initial))
           (equal (cadr record) (list (list :set-seed edge seed initial))))))
  :hints (("Goal"
           :use ((:instance s03-the-accepted-physical-settings-clock-has-no-clear-tape-or-sampler-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-work-clock-measures-the-binary-reset-input
                            (common (s260-source-configuration)))
                 (:instance s03-the-source-sampler-row-contact-has-two-nine-bit-rails
                            (common (s260-source-configuration)))
                 (:instance s03-the-physical-settings-write-installs-the-new-seed-and-reports-the-initial-generator
                            (common (s260-source-configuration)))
                 (:instance s03-a-disabled-tape-write-contact-produces-no-tape-write-row
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins))))
                 s03-the-parked-idle-source-clock-record-contains-only-command-and-tape-write-effects
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
           :in-theory (union-theories '(s03-trained-work-edge binary-append car-cons cdr-cons
                                        (:e equal) (:e bitp) (:e endp) s260-effect-rows)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
