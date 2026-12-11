(in-package "SV")
(include-book "source-head-cursor-from-working-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-parser-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-before-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-generator-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-busy-command-outputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-live-score-head-sets-the-work-cursor-busy-bit
  (implies (s03-head-live-cursor-p (s03-head-saved-cursor prior))
    (equal (car (s03-pre-head-saved-cursor prior)) 1))
  :hints (("Goal"
           :use s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
           :in-theory (enable s03-head-live-cursor-p)
           :do-not-induct t))))

(local (defthmd s03-each-in-range-logical-tape-probe-fits-the-head-tape-address
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 128))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-first-two-head-sampler-words-form-the-phase-row-pair
  (equal (take 2 words) (list (car words) (cadr words)))
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-the-saved-idle-sampler-phase-is-zero-on-the-actual-head-pin
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
    (implies (equal (car (s03-service-sampler-state prior)) 0)
      (equal (s260-pin '("sampler" . "phase") pre) 0)))
  :hints (("Goal"
           :use ((:instance s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words (pins pin))
                 (:instance s03-the-first-two-head-sampler-words-form-the-phase-row-pair
                            (words (s03-service-sampler-state prior))))
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (next `(mv-nth 0 (s03-configured-source-edge prior pins ,common)))
       (tape '(acl2::tp-get :tape sampled))
       (probe `(s03-saved-tape-matches-logical-tape-p-witness ,tape ,next))
       (base `((equal (car pins) 1) (bitp (cadr pins))
               (s03-head-live-cursor-p (s03-head-saved-cursor prior))
               (equal (car (s03-service-sampler-state prior)) 0)
               (s03-service-command-state-matches-reference-p prior sampled)
               (s03-saved-parser-fields-defined-p prior)
               (s03-saved-transmit-state-matches-reference-p prior cursor nil)
               (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
               (<= (len ,tape) 128)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled)))))
    `(progn
       (local (defthmd s03-the-released-head-pin-cannot-write-the-logical-tape
         (implies (and ,@base)
           (s03-saved-tape-matches-logical-tape-p ,tape ,next))
         :hints (("Goal"
                  :use (s03-a-live-score-head-sets-the-work-cursor-busy-bit
                        (:instance s03-each-in-range-logical-tape-probe-fits-the-head-tape-address
                                   (tape ,tape) (probe ,probe))
                        (:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                                   (common ,common))
                        (:instance stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls
                                   (probe ,probe))
                        (:instance s03-saved-tape-matches-logical-tape-p-necc (tape ,tape) (saved prior) (probe ,probe)))
                  :expand ((s03-saved-tape-matches-logical-tape-p ,tape ,next))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p s03-trained-work-edge
                                               (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-live-source-head-edge-observes-busy-and-disables-the-physical-seed-write
         (implies (and ,@base)
           (and (equal (s260-pin "rst_n" ,pre) 1)
                (equal (s260-pin "clear" ,pre) 0)
                (equal (s260-pin "seed_write" ,pre) 0)
                (equal (s260-pin '("sampler" . "phase") ,pre) 0)))
         :hints (("Goal"
                  :use (s03-a-live-score-head-sets-the-work-cursor-busy-bit
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (common ,common))
                        (:instance s03-the-saved-idle-sampler-phase-is-zero-on-the-actual-head-pin
                                   (pin pins) (common ,common))
                        (:instance stories260k-fit03-the-related-uart-history-determines-physical-clear-without-a-completion-or-winner-premise
                                   (pin pins) (reference sampled))
                        (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                                   (env ,env))
                        (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                                   (common ,common))
                        (:instance stories260k-fit03-either-physical-busy-contact-disables-append-step-launch-and-seed-write
                                   (env ,env)))
                  :in-theory (union-theories '(s03-measured-paths s260-pin s03-head-contact car-cons cdr-cons cons-equal
                                               (:e endp) (:e svar) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-score-head-clock-preserves-the-saved-tape-and-generator-through-the-last-score
         (implies (and ,@base)
           (and (s03-saved-tape-matches-logical-tape-p ,tape ,next)
                (equal (s03-saved-seed-and-generator ,next) (s03-saved-seed-and-generator prior))))
         :hints (("Goal"
                  :use (s03-the-released-head-pin-cannot-write-the-logical-tape
                        s03-a-live-source-head-edge-observes-busy-and-disables-the-physical-seed-write
                        (:instance s03-on-a-released-idle-source-clock-the-physical-generator-saved-words-do-not-change
                                   (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (common ,common)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
