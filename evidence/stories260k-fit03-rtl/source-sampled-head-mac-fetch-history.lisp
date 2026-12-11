(in-package "SV")
(include-book "source-sampled-head-mac-observed-core-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-read-ghost"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-operand-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-saved-mac-operands-match-observer-reads-p (prior ghost row col)
  (let ((saved (s03-physical-head-mac-registers prior)))
    (and (unsigned-byte-p 40 (nth 0 saved))
         (unsigned-byte-p 10 (nth 1 saved))
         (unsigned-byte-p 16 (nth 2 saved))
         (equal (cadr ghost)
                (s03-head-mac-read-rows row col (logext 40 (nth 0 saved))
                                        (logext 10 (nth 1 saved)) (logext 16 (nth 2 saved)))))))

(local (defthmd s03-reading-the-defined-low-word-agrees-with-signed-extension
  (implies (and (posp width) (unsigned-byte-p width raw))
    (equal (s260-pin-word raw width t) (logext width raw)))
  :hints (("Goal"
           :use ((:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (word (logext width raw))))
           :in-theory (enable bitops::cancel-logext-under-loghead acl2::loghead-identity acl2::signed-byte-p-logext)
           :do-not-induct t))))

(local (defthmd s03-a-defined-fetch-coefficient-decodes-to-its-signed-reference-word
  (implies (and (signed-byte-p 10 word) (equal raw (loghead 10 word)))
    (and (unsigned-byte-p 10 raw) (equal (logext 10 raw) word)))
  :hints (("Goal"
           :use ((:instance bitops::cancel-loghead-under-logext (bitops::m 10) (bitops::n 10) (bitops::x word))
                 (:instance bitops::unsigned-byte-p-of-loghead (bitops::size 10) (bitops::size1 10) (bitops::i word)))
           :in-theory (union-theories '(acl2::logext-identity (:e nfix) (:e posp) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-post-fetch-registers-project-the-three-measured-operand-contacts
  (implies (equal (s03-measured-paths *s03-head-mac-saved-paths* post) saved)
    (and (equal (nth 0 saved) (s03-head-contact "logit_q" post))
         (equal (nth 1 saved) (s03-head-contact "weight_q" post))
         (equal (nth 2 saved) (s03-head-contact "n_q" post))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact nth
                                        car-cons cdr-cons (:e svar) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (work-next `(mv-nth 0 (s03-work-edge ,env)))
       (source-next '(mv-nth 0 (s03-observe-sampled-source-edge prior pins edge ghost)))
       (ghost-next '(mv-nth 2 (s03-observe-sampled-source-edge prior pins edge ghost)))
       (cursor '(s03-head-saved-cursor prior))
       (base `((s03-released-tied-logit-clock-p ,pre age row col)
               (equal (s260-pin '("tape_ram" . "CEA") ,pre) 0)
               (s03-head-live-cursor-p ,cursor) (equal (nth 2 ,cursor) age)
               (equal (car pins) 1) (equal (s03-core-saved-fault prior) 0)
               (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
               (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
               (equal (car (s03-service-sampler-state prior)) 0))))
    `(progn
       (local (defthmd s03-released-fetch-and-wait-clocks-preserve-the-work-state-and-measure-the-read-history
         (implies (and ,@base (or (equal age 0) (equal age 1)))
           (and (equal ,source-next ,work-next)
                (equal ,ghost-next
                       (list (car ghost)
                             (if (equal age 0)
                                 (s03-head-mac-read-rows
                                  row col
                                  (s260-pin-word (s03-physical-logit-row row prior) 40 t)
                                  (acl2::tp-read (list :rom :emb 0 row col) nil (acl2::stories260k-fixed-rom) nil)
                                  (s260-pin-word (s03-physical-final-normalization-word col prior) 16 t))
                               (append (cadr ghost) nil))))))
         :hints (("Goal"
                  :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                        (:instance stories260k-fit03-the-configured-tied-mac-clock-observes-the-three-fetches-trained-issue-or-logit-retirement-in-order
                                   (owner (car ghost)) (earlier-reads (cadr ghost)))
                        stories260k-fit03-a-released-head-clock-starts-its-read-group-at-fetch-and-retains-its-measured-rows)
                  :in-theory (union-theories '(s03-trained-work-edge s03-released-tied-logit-clock-p
                                               s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p
                                               s03-measured-paths s03-head-contact s260-pin mv-nth
                                               car-cons cdr-cons cons-equal endp (:e equal) acl2::binary-append (:e svar)
                                               (:e endp) (:e zp) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-observed-tied-mac-fetch-sets-both-the-saved-operands-and-the-read-history
         (implies (and ,@base (equal age 0)
                       (unsigned-byte-p 40 (s03-physical-logit-row row prior))
                       (unsigned-byte-p 16 (s03-physical-final-normalization-word col prior)))
           (s03-saved-mac-operands-match-observer-reads-p ,source-next ,ghost-next row col))
         :hints (("Goal"
                  :use (s03-released-fetch-and-wait-clocks-preserve-the-work-state-and-measure-the-read-history
                        (:instance stories260k-fit03-the-tied-mac-fetch-uses-the-saved-dot-and-activation-and-the-fixed-reference-coefficient
                                   (ram nil) (tape nil))
                        (:instance stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                                   (common ,common))
                        (:instance s03-the-post-fetch-registers-project-the-three-measured-operand-contacts
                                   (post ,post) (saved (s03-physical-head-mac-registers ,work-next)))
                        (:instance s03-reading-the-defined-low-word-agrees-with-signed-extension
                                   (width 40) (raw (s03-physical-logit-row row prior)))
                        (:instance s03-reading-the-defined-low-word-agrees-with-signed-extension
                                   (width 16) (raw (s03-physical-final-normalization-word col prior)))
                        (:instance s03-a-defined-fetch-coefficient-decodes-to-its-signed-reference-word
                                   (raw (s03-head-contact "weight_q" ,post))
                                   (word (acl2::tp-read (list :rom :emb 0 row col) nil
                                                       (acl2::stories260k-fixed-rom) nil)))
                        (:instance bitops::unsigned-byte-p-of-loghead
                                   (bitops::size 10) (bitops::size1 10)
                                   (bitops::i (acl2::tp-read (list :rom :emb 0 row col) nil
                                                            (acl2::stories260k-fixed-rom) nil))))
                  :in-theory (union-theories '(s03-saved-mac-operands-match-observer-reads-p
                                               bitops::cancel-loghead-under-logext acl2::logext-identity
                                               bitops::unsigned-byte-p-of-loghead car-cons cdr-cons
                                               (:e posp) (:e natp) (:e nfix) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-observed-tied-mac-wait-clock-preserves-the-read-history-and-fetched-operands
         (implies (and ,@base (equal age 1)
                       (s03-saved-mac-operands-match-observer-reads-p prior ghost row col))
           (s03-saved-mac-operands-match-observer-reads-p ,source-next ,ghost-next row col))
         :hints (("Goal"
                  :use (s03-released-fetch-and-wait-clocks-preserve-the-work-state-and-measure-the-read-history
                        (:instance stories260k-fit03-a-released-age-one-head-clock-holds-all-three-fetched-operands-until-issue
                                   (common ,common)))
                  :in-theory (union-theories '(s03-saved-mac-operands-match-observer-reads-p
                                               s03-head-mac-read-rows acl2::binary-append endp
                                               car-cons cdr-cons cons-equal (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
