(in-package "SV")
(include-book "source-sampled-idle-receive-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-settings-sampler-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-settings-generator-initialization-has-four-defined-seed-and-generator-words
  (let ((pair (acl2::ts-initial seed)))
    (s03-seed-word-tuple-defined-p (append pair pair)))
  :hints (("Goal"
           :use s03-reference-initial-generator-is-a-pair-of-unsigned-64-bit-words
           :in-theory (union-theories '(s03-seed-word-tuple-defined-p true-listp len binary-append
                                        car-cons cdr-cons (:e endp) (:e binary-+) (:e zp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (cycle `(acl2::ts-cycle pins edge ,rom reference))
       (source `(mv-nth 0 ,clock)) (after `(mv-nth 0 ,cycle)) (owner `(mv-nth 2 ,clock))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (tx `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
               (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (actions '(s03-sampled-idle-command-actions reference))
       (base `((equal (car pins) 1) (bitp (cadr pins)) (not (acl2::tp-get :tx reference))
               (s03-reusable-sampled-parked-state-p prior ghost reference cursor ,rom)
               (s03-settings-byte-list-p (acl2::tp-get :partial reference))))
       (quiet (loop$ for field in '(1 2 3 4) collect `(equal (nth ,field ,actions) 0)))
       (settings '((s03-reference-accepts-settings-p reference)))
       (next-parked `(s03-reusable-sampled-parked-state-p ,source ,owner ,after ,tx ,rom))
       (reply `(s03-reusable-sampled-reply-p ,source ,owner ,after ,tx ,rom))
       (match `(s03-source-and-reference-clocks-agree-p (list pins) prior edge ghost ,rom reference)))
    `(progn
       (defthmd stories260k-fit03-an-incomplete-or-rejected-idle-packet-matches-and-keeps-the-service-reusable
         (implies (and ,@base ,@quiet)
           (and ,match ,next-parked (implies (acl2::tp-get :tx ,after) ,reply)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                                   (rom ,rom))
                        (:instance s03-a-matching-idle-receiver-with-unchanged-tape-and-related-sampler-restores-the-reusable-boundary
                                   (rom ,rom))
                        (:instance s03-a-released-idle-dispatch-without-clear-or-seed-write-preserves-the-idle-sampler-and-generator
                                   (rom ,rom))
                        ,@(loop$ for key in '(:tape :cached :ram :plan :phase :rng :seed) collect
                            `(:instance stories260k-fit03-the-actual-quiet-idle-dispatch-from-a-reusable-state-matches-its-uart-and-no-work
                                        (rom ,rom) (key ,key))))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p s03-trained-work-edge
                                               s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                               (:e member-equal) (:e endp) (:e svar) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (local (defthmd s03-the-accepted-settings-from-a-reusable-state-asserts-only-the-settings-command-strobe
         (implies (and ,@base ,@settings)
           (and (equal (nth 1 ,actions) 0)
                (equal (s260-pin "clear" ,pre) 0) (equal (s260-pin "append_ok" ,pre) 0)
                (equal (s260-pin "start" ,pre) 0) (equal (s260-pin "seed_write" ,pre) 1)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                                   (rom ,rom))
                        (:instance s03-the-reference-settings-checksum-selects-the-seed-write-and-version-two-reply
                                   (sampled reference) (winner 0))
                        (:instance s03-a-released-reference-settings-command-drives-the-physical-seed-write-and-reply
                                   (sampled reference) (common ,common) (winner 0)))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p s03-reference-accepts-settings-p
                                               s03-sampled-idle-command-actions s03-trained-work-edge
                                               nth car-cons cdr-cons (:e len) (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-accepted-settings-command-matches-and-starts-a-reusable-reply
         (implies (and ,@base ,@settings)
           (and ,match ,reply))
         :hints (("Goal"
                  :use (s03-the-accepted-settings-from-a-reusable-state-asserts-only-the-settings-command-strobe
                        (:instance stories260k-fit03-the-actual-accepted-settings-from-a-reusable-state-matches-the-seed-install-and-uart
                                   (rom ,rom))
                        (:instance s03-a-reference-settings-clock-installs-the-request-seed-and-replies-with-one-event
                                   (sampled reference) (rom ,rom))
                        (:instance s03-a-settings-generator-initialization-has-four-defined-seed-and-generator-words
                                   (seed (acl2::tp-get :seed ,after)))
                        (:instance s03-a-physical-settings-write-leaves-the-typed-actual-sampler-idle (common ,common))
                        (:instance s03-a-matching-idle-receiver-with-unchanged-tape-and-related-sampler-restores-the-reusable-boundary
                                   (rom ,rom))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                  :in-theory (union-theories '(s03-trained-work-edge car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
