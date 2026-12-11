(in-package "SV")
(include-book "source-head-fetch-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-scratch-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-tied-weight-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-access-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-weight-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-the-tied-head-weight-address-decodes-to-the-exact-embedding-coordinate
  (let ((address (+ (* 64 row) col)) (key (list :rom :emb 0 row col)))
    (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 col))
      (and (natp address) (< address 260032)
           (equal (s260-address-from-pins :weights address) key))))
  :hints (("Goal"
           :use ((:instance s03-a-trained-weight-coordinate-round-trips-through-its-physical-address
                            (bank :emb) (ell 0)))
           :in-theory (e/d (s03-trained-weight-coordinate-p s14-flat-address s14-rom-offset natp
                           unsigned-byte-p integer-range-p)
                           (s260-address-from-pins floor mod))
           :do-not-induct t)))

(local (defthmd s03-the-released-tied-mac-state-identifies-its-measured-program-counter
  (implies (s03-released-tied-logit-clock-p pre age row col)
    (equal (s03-head-contact "pc" pre) 99))
  :hints (("Goal"
           :in-theory (union-theories '(s03-released-tied-logit-clock-p s03-released-head-state-p
                                        s03-head-contact s03-measured-paths cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-mac-observed-memory-pipeline-and-weight-vectors-project-their-real-contacts
  (and (implies (equal (s03-measured-paths *s03-head-memory-control-paths* pre) (list read row write row read col 0))
         (and (equal (s03-head-contact "logit_re" pre) read) (equal (s03-head-contact "logit_ra" pre) row)
              (equal (s03-head-contact "logit_we" pre) write) (equal (s03-head-contact "logit_wa" pre) row)
              (equal (s03-head-contact "n_re" pre) read) (equal (s03-head-contact "n_ra" pre) col)))
       (implies (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre) (list issue 1 1 6 1 age))
         (and (equal (s03-head-contact "op" pre) 6) (equal (s03-head-contact "multiply" pre) 1)
              (equal (s03-head-contact "use_w10" pre) 1) (equal (s03-head-contact "issue" pre) issue)))
       (implies (equal (s03-measured-paths *s03-weight-read-physical-paths* pre) (list read address weight))
         (and (equal (s03-head-contact "weight_read" pre) read)
              (equal (s03-head-contact "weight_addr" pre) address))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact car-cons cdr-cons cons-equal
                                        (:e svar) (:e endp)) (theory 'minimal-theory))))))

(defthmd stories260k-fit03-each-released-tied-mac-clock-exposes-the-exact-three-fetch-gates-and-coordinates
  (b* (((mv & pre &) (s03-work-edge env))
       (read (if (equal age 0) 1 0))
       (retire (if (equal age 7) 1 0)))
    (implies (s03-released-tied-logit-clock-p pre age row col)
      (and (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths* pre)
           (equal (s03-head-contact "pc" pre) 99)
           (equal (s03-head-contact "logit_re" pre) read)
           (equal (s03-head-contact "logit_ra" pre) row)
           (equal (s03-head-contact "logit_we" pre) retire)
           (equal (s03-head-contact "logit_wa" pre) row)
           (equal (s03-head-contact "n_re" pre) read)
           (equal (s03-head-contact "n_ra" pre) col)
           (equal (s03-head-contact "weight_read" pre) read)
           (equal (s03-head-contact "weight_addr" pre) (+ (* 64 row) col))
           (equal (s03-head-contact "op" pre) 6)
           (equal (s03-head-contact "multiply" pre) 1)
           (equal (s03-head-contact "use_w10" pre) 1)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0)))))
  :hints (("Goal"
           :use (s03-a-released-tied-logit-slot-reads-its-coefficient-only-at-age-zero
                 s03-released-tied-logit-clock-has-the-active-pipeline-controls
                 (:instance s03-the-physical-head-scratch-ports-follow-the-released-slot-coordinate (pc 99) (column col))
                 (:instance s03-the-released-tied-mac-state-identifies-its-measured-program-counter
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-mac-observed-memory-pipeline-and-weight-vectors-project-their-real-contacts
                            (pre (mv-nth 1 (s03-work-edge env))) (read (if (equal age 0) 1 0))
                            (write (if (equal age 7) 1 0)) (issue (if (equal age 2) 1 0))
                            (address (+ (* 64 row) col)) (weight (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge env)))))
                 stories260k-fit03-at-the-physical-tied-logit-mac-pc-the-observer-has-no-unrelated-access-enables
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-head-mac-unrelated-access-paths*) (sample (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-released-tied-logit-clock-p s03-described-head-memory-ports
                                        car-cons cdr-cons cons-equal
                                        (:e equal) (:e endp) (:e len) (:e repeat) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-three-post-fetch-contacts-are-the-first-three-saved-mac-registers
  (implies (equal (s03-measured-paths *s03-head-mac-saved-paths* post) regs)
    (and (equal (s03-head-contact "logit_q" post) (nth 0 regs))
         (equal (s03-head-contact "weight_q" post) (nth 1 regs))
         (equal (s03-head-contact "n_q" post) (nth 2 regs))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact nth
                                        car-cons cdr-cons (:e svar) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd stories260k-fit03-the-tied-mac-fetch-uses-the-saved-dot-and-activation-and-the-fixed-reference-coefficient
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre post) (s03-work-edge env))
       (key (list :rom :emb 0 row col))
       (value (acl2::tp-read key ram (acl2::stories260k-fixed-rom) tape)))
    (implies (s03-released-tied-logit-clock-p pre 0 row col)
      (and (equal (s03-head-contact "logit_q" post) (s03-physical-logit-row row prior))
           (equal (s03-head-contact "n_q" post) (s03-physical-final-normalization-word col prior))
           (equal (s03-head-contact "weight_q" post) (loghead 10 value))
           (signed-byte-p 10 value))))
  :hints (("Goal"
           :use (stories260k-fit03-the-first-released-tied-logit-clock-fetches-the-three-actual-mac-inputs
                 (:instance stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                            (common (s260-source-configuration)))
                 (:instance s03-the-three-post-fetch-contacts-are-the-first-three-saved-mac-registers
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (regs (s03-physical-head-mac-registers
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                 (:instance stories260k-fit03-every-trained-weight-coordinate-agrees-with-the-signed-reference-coefficient
                            (bank :emb) (ell 0))
                 stories260k-fit03-every-trained-tied-weight-image-word-matches-its-vocabulary-row-and-activation-column
                 (:instance s03-head-logit-and-normalization-words-use-the-saved-arrays-in-each-configured-edge
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-released-tied-logit-clock-p s03-trained-weight-coordinate-p
                                        unsigned-byte-p integer-range-p natp car-cons cdr-cons cons-equal
                                        (:e assoc-equal) (:e expt) (:e binary-*) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
