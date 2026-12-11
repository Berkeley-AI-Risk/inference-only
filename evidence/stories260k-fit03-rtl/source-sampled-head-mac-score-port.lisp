(in-package "SV")
(include-book "source-sampled-head-related-mac-scratch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-capture-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-mac-score-result-uses-typed-live-and-retirement-rails
  (implies (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
              (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s03-bit-contact-components-fit-p
                                   s03-four-state-words-fit-the-declared-widths-p)))))

(local (defthmd s03-the-ordinary-sampler-frame-and-measured-score-pins-give-the-exact-input-vector
  (b* ((input (s03-measured-paths *s03-sampler-service-paths* pre))
       (seed (nth 3 input)) (value (nth 6 input)))
    (implies (and (s03-released-score-input-p input)
                  (equal (s03-measured-paths *s03-observed-score-index-paths* pre) (list write row)))
      (and (equal input (list 1 0 0 seed write row value))
           (implies (equal (s03-measured-paths '("score_write" "score_index" "score") pre)
                           (list write row data))
             (equal value data)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-released-score-input-p nth
                                        cons-equal car-cons cdr-cons (:e zp) (:e binary-+) (:e endp) (:e svar) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (cfg `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (input `(s03-measured-paths *s03-sampler-service-paths* ,cfg))
       (age '(acl2::tp-get :age reference))
       (index '(acl2::tp-get :index reference))
       (row `(floor ,index 64)) (col `(mod ,index 64))
       (write `(if (and (equal ,age 7) (equal ,col 63)) 1 0))
       (raw '(nth 7 (s03-physical-head-mac-registers prior)))
       (conditions `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
                     (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
                     (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
                     (not (acl2::s03-sampled-reference-receives-clear-p reference)))))
    `(progn
       (local (defthmd s03-the-related-tied-mac-controls-project-the-exact-measured-score-strobe
         (implies (and ,@conditions)
           (and (s03-released-score-input-p ,input)
                (equal (s03-measured-paths *s03-observed-score-index-paths* ,cfg) (list ,write ,row))))
         :hints (("Goal"
                  :use (stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        stories260k-fit03-a-related-released-head-clock-preserves-the-paired-observer-state-until-arithmetic-finishes
                        (:instance stories260k-fit03-synchronized-head-budgets-identify-the-exact-physical-clear-and-mac-coordinates
                                   (cursor (s03-head-saved-cursor prior)) (rom ,rom))
                        (:instance stories260k-fit03-a-released-live-head-edge-defines-the-physical-score-strobe-and-row
                                   (pins pin) (common ,common))
                        (:instance s03-a-released-head-edge-supplies-binary-score-controls-and-the-last-row-strobe
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths *s03-observed-score-index-paths*) (env ,env)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-configured-source-edge
                                               nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal)
                                               (:e s03-known-measured-paths-p))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-related-released-mac-clocks-present-only-the-final-column-to-the-score-registers
         (implies (and ,@conditions)
           (and (equal ,input (list 1 0 0 (nth 3 ,input) ,write ,row (nth 6 ,input)))
                (implies (and (equal ,age 7) (equal ,col 63) (unsigned-byte-p 64 ,raw))
                  (equal (nth 6 ,input) (loghead 40 ,raw)))))
         :hints (("Goal"
                  :use (s03-the-related-tied-mac-controls-project-the-exact-measured-score-strobe
                        stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        (:instance stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths (env ,env))
                        (:instance s03-the-mac-score-result-uses-typed-live-and-retirement-rails (pre ,pre))
                        (:instance stories260k-fit03-a-released-final-logit-column-sends-the-saved-mac-word-to-the-sampler
                                   (pins pin) (common ,common) (row ,row))
                        (:instance s03-the-ordinary-sampler-frame-and-measured-score-pins-give-the-exact-input-vector
                                   (pre ,cfg) (row ,row) (write ,write) (data (loghead 40 ,raw))))
                  :in-theory (union-theories '(s03-configured-source-edge (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
