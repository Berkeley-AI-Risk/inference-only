(in-package "SV")

(include-book "embedding-tied-metadata-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-tied-header-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-tied-token-metadata-window
  (token reads request request-clocks dispatch-clocks stalls fifo-clocks owner-clocks envs outs)
  (let ((capture (fq468-tied-metadata-response-capture request request-clocks dispatch-clocks stalls fifo-clocks)))
    (and (fq468-tied-metadata-owned-transaction-window
          (logtail 6 token) (logtail 3 (loghead 6 token))
          request request-clocks dispatch-clocks stalls fifo-clocks owner-clocks envs outs)
         (fq468-tied-metadata-token-emission-schedule token reads capture envs outs))))

(local (defthm fq468-tied-metadata-owned-window-provides-the-reader-capture-clock
  (implies (fq468-tied-metadata-owned-transaction-window
            group index request request-clocks dispatch-clocks stalls fifo-clocks owner-clocks envs outs)
           (fq468-tied-metadata-capture-clock
            (fq468-tied-metadata-response-capture request request-clocks dispatch-clocks stalls fifo-clocks)
            envs outs))
  :hints (("Goal" :in-theory (enable fq468-tied-metadata-owned-transaction-window)))
  :rule-classes nil))

; Keep the concrete metadata image opaque while matching the token's word index.
(set-rewrite-stack-limit 4000)

(defthm fq468-g50-authenticated-request-supplies-the-token-metadata-emission
  (let* ((outs (fq468-outputs envs initst))
         (capture (fq468-tied-metadata-response-capture request request-clocks dispatch-clocks stalls fifo-clocks)))
    (implies (fq468-tied-token-metadata-window
              token reads request request-clocks dispatch-clocks stalls fifo-clocks owner-clocks envs outs)
             (fq468-tied-metadata-token-emission token reads capture envs outs)))
  :hints (("Goal"
           :use (fq468-pinned-tied-metadata-record-for-the-selected-token-lane
                 (:instance fq468-g50-tied-metadata-request-delivers-its-pinned-word-to-the-child-capture
                   (group (logtail 6 token)) (index (logtail 3 (loghead 6 token))) (k request))
                 (:instance fq468-tied-metadata-owned-window-provides-the-reader-capture-clock
                   (group (logtail 6 token)) (index (logtail 3 (loghead 6 token))) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-tied-token-metadata-window fq468-tied-metadata-token-emission
                            fq468-tied-metadata-token-emission-schedule)
                           (fq468-outputs fq468-tied-metadata-owned-transaction-window
                            fq468-tied-metadata-response-capture fq468-tied-metadata-capture-clock
                            fq468-tied-metadata-emission-window fq468-tied-metadata-reset-released
                            fq468-tied-metadata-live-sample fq468-tied-metadata-pin
                            fq468-tied-real-metadata-record-p fq468-after-clocks nth loghead logtail unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
