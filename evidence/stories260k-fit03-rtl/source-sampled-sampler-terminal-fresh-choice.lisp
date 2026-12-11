(in-package "SV")
(include-book "source-sampler-fresh-terminal-selection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-phase-clock-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-prepared-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-terminal-related-tape-count-fits-the-source-length-wire
  (implies (and (s03-active-sampler-command-history-state-p saved edge sampled cursor)
                (equal length (len (acl2::tp-get :tape sampled))))
    (unsigned-byte-p 8 length))
  :hints (("Goal"
           :in-theory (enable s03-active-sampler-command-history-state-p unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom '(acl2::stories260k-fixed-rom))
       (tape '(acl2::tp-get :tape sampled))
       (rng '(acl2::tp-get :rng sampled))
       (fresh `(acl2::s03-fresh-model-before-final-normalization ,rom ,tape))
       (normalized `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 (1- (len ,tape))) ,fresh ,rom ,tape))
       (head-start '(s03-service-sampler-state prior))
       (prepared `(s03-service-state-after-pins head prior ,common))
       (last-state `(s03-service-state-after-pins sampling ,prepared ,common))
       (env `(s03-source-edge-environment ,last-state last-pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (port-length `(svex-env-lookup "length" ,pre))
       (last-registers `(s03-service-sampler-state ,last-state))
       (choice '(if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                      (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled))
                   511 (acl2::tp-get :selected sampled)))
       (base `((true-listp head) (equal (len head) 266240)
               (mv-nth 2 (s03-run-measured-head-score-clocks head prior ,common))
               (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
               (equal (s03-core-saved-fault prior) 0)
               (equal (car ,head-start) 0) (s03-local-sampler-generator-defined-p ,head-start)
               (equal ,rng (list (nth 13 ,head-start) (nth 14 ,head-start)))
               (s03-physical-normalization-matches-reference-p prior ,normalized ,tape)
               (equal (len sampling) 3137)
               (s03-released-uncleared-sampling-pin-prefix-p sampling ,prepared ,common)
               (equal (car last-pins) 1) (bitp (cadr last-pins))
               (s03-active-sampler-command-history-state-p ,last-state edge sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget ,last-registers) 1)
               (s03-physical-core-engines-are-parked-p ,last-state)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-sampler-numeric-registers-match-p ,last-registers sampled))))
    `(defthmd stories260k-fit03-the-related-last-crossing-chooses-the-fresh-token-after-the-released-head-and-sampler-history
       (implies (and ,@base)
         (equal (car (acl2::ts-fresh-sample ,rom ,tape ,rng)) ,choice))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                                 (prior ,last-state) (pins last-pins))
                      (:instance s03-the-terminal-related-tape-count-fits-the-source-length-wire
                                 (saved ,last-state) (length ,port-length))
                      (:instance s03-source-sampling-release-extends-through-the-final-edge
                                 (prefix sampling) (pins last-pins) (prior ,prepared) (common ,common))
                      (:instance s03-configured-row-prefix-and-suffix-states-compose
                                 (prefix head) (suffix sampling) (common ,common))
                      stories260k-fit03-the-matching-head-and-sampling-history-derives-the-fresh-terminal-cdf-selection)
                :in-theory (union-theories '(s260-pin (:e svar) (:e bitp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
