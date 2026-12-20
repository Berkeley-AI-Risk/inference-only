(in-package "SV")

(include-book "embedding-tied-metadata-emission"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-tied-header-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-first-step-owned-header-window
  (token header reads later request request-clocks dispatch-clocks metadata-stalls fifo-clocks owner-clocks envs outs)
  (let ((capture (fq468-tied-metadata-response-capture
                  request request-clocks dispatch-clocks metadata-stalls fifo-clocks)))
    (and (equal header (fq468-tied-header-accept-sample reads capture later))
         (fq468-tied-token-metadata-window
          token reads request request-clocks dispatch-clocks metadata-stalls fifo-clocks owner-clocks envs outs)
         (fq468-tied-header-retirement-window token reads capture later envs outs))))

(defthm fq468-g50-owned-metadata-request-installs-the-first-step-header
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-first-step-owned-header-window
              token header reads later request request-clocks dispatch-clocks metadata-stalls
              fifo-clocks owner-clocks envs outs)
             (and (unsigned-byte-p 12 token) (< token 4019)
                  (fq468-tied-header-consumer-clock token header envs outs)
                  (equal (fq468-tied-header-pair (loghead 6 token) header outs)
                         (fq468-tied-header-model-fields token))
                  (equal (fq468-tied-header-consumer-pin 'header-ready-seen header outs) 1)
                  (equal (fq468-tied-header-consumer-pin 'next-column (+ 2 header) outs) 0)
                  (equal (fq468-tied-header-consumer-pin 'next-exponent (+ 2 header) outs)
                         (car (fq468-tied-header-model-fields token)))
                  (equal (fq468-tied-header-consumer-pin 'next-multiplier (+ 2 header) outs)
                         (cdr (fq468-tied-header-model-fields token))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-authenticated-request-supplies-the-token-metadata-emission
                   (stalls metadata-stalls))
                 (:instance fq468-g50-counted-metadata-supplies-the-selected-header-at-completion
                   (n reads) (k (fq468-tied-metadata-response-capture
                                  request request-clocks dispatch-clocks metadata-stalls fifo-clocks))))
           :in-theory
           (e/d (fq468-first-step-owned-header-window fq468-tied-header-retirement-window
                 fq468-tied-metadata-token-emission fq468-tied-metadata-token-emission-schedule)
                (fq468-outputs fq468-tied-metadata-response-capture fq468-tied-token-metadata-window
                 fq468-tied-header-accept-sample fq468-tied-header-row-write-clock
                 fq468-tied-header-reader-state fq468-tied-header-reader-clock
                 fq468-tied-header-following-metadata-clocks fq468-tied-header-offered-rows
                 fq468-tied-header-live-control-sample fq468-tied-header-consumer-clock
                 fq468-tied-header-pair fq468-tied-header-model-fields fq468-tied-header-consumer-pin
                 fq468-tied-header-control-pin fq468-tied-header-control-fsm-constraints
                 fq468-tied-metadata-capture-clock fq468-tied-metadata-emission-window
                 fq468-tied-metadata-reset-released fq468-tied-metadata-live-sample
                 fq468-tied-metadata-pin fq468-tied-group-lanes fq468-after-clocks fq468-clock
                 loghead logtail nth unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
