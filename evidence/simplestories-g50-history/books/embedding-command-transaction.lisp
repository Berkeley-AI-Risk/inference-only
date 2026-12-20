(in-package "SV")

(include-book "embedding-shell-ordinal-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-shell-request-origin" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-ordinal-transactions" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The same reset edge starts both the shell and the authenticated service.
; All offsets are core clocks after its post-edge low sample.
(defund fq468-embedding-reply-epoch (n a k envs outs)
  (let* ((start (+ 2 k))
         (accept (fq468-after-clocks n start))
         (rank (len (fq468-q2-accepted :response t n start outs)))
         (retire (fq468-after-clocks a start)))
    (and (natp n)
         (equal a (fq468-q2-admission-offset :response n start rank outs))
         (fq468-q2-reset-release-clock :response k envs outs)
         (fq468-clock (fq468-model-accounting-release-fsm-constraints) k envs outs)
         (fq468-q2-window :response n start envs outs)
         (fq468-q2-live-clock :response accept envs outs)
         (fq468-embedding-reader-reply-clock accept envs outs)
         (fq468-shell-response-origin-clock retire envs outs)
         (fq468-auth-healthy-queue-clock retire envs outs)
         (fq468-model-alignment-window a start envs outs))))

(defthm fq468-g50-embedding-reply-selects-one-ordered-shell-owned-model-transaction
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (retire (fq468-after-clocks a start))
         (admit (fq468-after-clocks b start))
         (terminal (fq468-after-clocks n start))
         (rank (fq468-auth-transfer-count 'retire-seen a start outs))
         (d (fq468-auth-transfer-offset 'dispatch-seen a start rank outs))
         (owner-clocks (- (- a b) 1))
         (fifo-clocks (- (- n a) 1)))
    (implies (and (fq468-embedding-reply-epoch n a k envs outs)
                  (equal b (fq468-auth-transfer-offset 'admit-seen a start rank outs)))
             (and (natp b) (< b d) (< d a) (< a n)
                  (equal (fq468-owner-pin 'layer-seen admit outs) 0)
                  (equal (fq468-auth-queue-control-pin 'admit-seen admit outs) 1)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen (fq468-after-clocks d start) outs) 1)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                  (fq468-shell-service-response-clock retire envs outs)
                  (fq468-owner-request-reaches-response-head owner-clocks admit envs outs)
                  (equal (fq468-after-clocks owner-clocks (+ 2 admit)) retire)
                  (fq468-shell-counted-retirement-window :response fifo-clocks retire envs outs)
                  (equal (fq468-after-clocks fifo-clocks (+ 2 retire)) terminal)
                  (equal (fq468-embedding-memory-pin 'reader-fault terminal outs)
                         (fq468-model-service-pin 'response-fault retire outs))
                  (equal (fq468-embedding-memory-pin 'reader-data terminal outs)
                         (fq468-model-service-pin 'response-data retire outs)))))
  :hints (("Goal"
           :use (fq468-g50-embedding-response-selects-its-authenticated-retirement-from-reset-release
                 fq468-g50-owner-and-auth-service-start-empty-together
                 (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
                   (k (+ 2 k)) (n a) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-auth-retirement-selects-its-earlier-admission-and-dispatch
                   (k (+ 2 k)) (n a))
                 (:instance fq468-g50-authenticated-retirement-matches-the-admitted-owner
                   (k (+ 2 k)) (n a) (a b))
                 (:instance fq468-tracked-model-admission-records-a-binary-owner
                   (k (fq468-after-clocks b (+ 2 k))) (n (- (- a b) 1)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-embedding-reply-epoch)
                           (fq468-model-accounting-release-fsm-constraints
                            fq468-clock fq468-outputs fq468-after-clocks fq468-auth-transfer-count fq468-auth-transfer-offset
                            fq468-q2-accepted fq468-q2-admission-offset fq468-q2-reset-release-clock fq468-q2-window fq468-q2-live-clock
                            fq468-g50-owner-ring-ok fq468-model-aligned-occupancy fq468-model-alignment-window
                            fq468-auth-healthy-queue-window fq468-auth-healthy-queue-clock fq468-shell-response-origin-clock
                            fq468-embedding-reader-reply-clock fq468-auth-queue-control-pin fq468-owner-pin
                            fq468-shell-service-response-clock fq468-owner-request-reaches-response-head
                            fq468-shell-counted-retirement-window fq468-embedding-memory-pin fq468-model-service-pin logbitp))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-embedding-reply-selects-the-earlier-request-and-its-queue-windows
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (retire (fq468-after-clocks a start))
         (admit (fq468-after-clocks b start))
         (request (fq468-after-clocks r start))
         (accept (fq468-after-clocks n start))
         (rank (fq468-auth-transfer-count 'retire-seen a start outs))
         (d (fq468-auth-transfer-offset 'dispatch-seen a start rank outs))
         (request-clocks (- (- b r) 1))
         (owner-clocks (- (- a b) 1))
         (fifo-clocks (- (- n a) 1)))
    (implies (and (fq468-embedding-reply-epoch n a k envs outs)
                  (equal b (fq468-auth-transfer-offset 'admit-seen a start rank outs))
                  (equal r (fq468-q2-admission-offset :request b start (len (fq468-q2-accepted :request t b start outs)) outs))
                  (fq468-shell-request-origin-clock admit envs outs)
                  (fq468-q2-reset-release-clock :request k envs outs)
                  (fq468-q2-window :request b start envs outs)
                  (fq468-embedding-reader-request-clock request envs outs))
             (and (natp r) (< r b) (< b d) (< d a) (< a n)
                  (fq468-q2-admitted-record-retires :request request-clocks request envs outs)
                  (equal (fq468-after-clocks request-clocks (+ 2 request)) admit)
                  (fq468-shell-service-request-clock admit envs outs)
                  (fq468-owner-request-reaches-response-head owner-clocks admit envs outs)
                  (equal (fq468-after-clocks owner-clocks (+ 2 admit)) retire)
                  (fq468-shell-service-response-clock retire envs outs)
                  (fq468-q2-admitted-record-retires :response fifo-clocks retire envs outs)
                  (equal (fq468-after-clocks fifo-clocks (+ 2 retire)) accept)
                  (equal (fq468-auth-request-write-pin 'address-seen admit outs)
                         (fq468-embedding-memory-pin 'req-address-seen request outs))
                  (equal (fq468-embedding-memory-pin 'reader-fault accept outs)
                         (fq468-model-service-pin 'response-fault retire outs))
                  (equal (fq468-embedding-memory-pin 'reader-data accept outs)
                         (fq468-model-service-pin 'response-data retire outs)))))
  :hints (("Goal"
           :use (fq468-g50-embedding-reply-selects-one-ordered-shell-owned-model-transaction
                 (:instance fq468-g50-an-authenticated-shell-admission-is-a-shell-request-pop
                   (k (fq468-after-clocks b (+ 2 k))))
                 (:instance fq468-g50-shell-pop-selects-its-admission-from-reset-release (kind :request) (n b) (a r))
                 (:instance fq468-g50-counted-shell-request-enters-the-authenticated-service
                   (k (fq468-after-clocks r (+ 2 k))) (n (- (- b r) 1)))
                 (:instance fq468-g50-counted-shell-response-reaches-the-embedding-reader
                   (k (fq468-after-clocks b (+ 2 k))) (owner-clocks (- (- a b) 1)) (fifo-clocks (- (- n a) 1))))
           :in-theory (e/d (fq468-embedding-reply-epoch)
                           (fq468-clock fq468-model-accounting-release-fsm-constraints fq468-outputs fq468-after-clocks
                            fq468-auth-transfer-count fq468-auth-transfer-offset fq468-q2-admission-offset fq468-q2-accepted
                            fq468-q2-reset-release-clock fq468-q2-live-clock fq468-q2-pin fq468-q2-window
                            fq468-q2-incoming fq468-q2-outgoing fq468-q2-admitted-record-retires
                            fq468-auth-healthy-queue-clock fq468-model-alignment-window fq468-auth-queue-control-pin fq468-owner-pin
                            fq468-shell-request-origin-clock fq468-shell-response-origin-clock fq468-shell-counted-retirement-window
                            fq468-shell-service-request-clock fq468-shell-service-response-clock fq468-owner-request-reaches-response-head
                            fq468-embedding-reader-request-clock fq468-embedding-reader-reply-clock fq468-auth-request-write-pin
                            fq468-embedding-memory-pin fq468-model-service-pin))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-embedding-reply-selects-the-authenticated-address-and-source-tag
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (retire (fq468-after-clocks a start))
         (rank (fq468-auth-transfer-count 'retire-seen a start outs))
         (admit (fq468-after-clocks b start))
         (dispatch (fq468-after-clocks d start))
         (dispatch-clocks (- (- d b) 1))
         (retire-clocks (- (- a d) 1))
         (address (fq468-auth-request-write-pin 'address-seen admit outs)))
    (implies (and (fq468-embedding-reply-epoch n a k envs outs)
                  (equal b (fq468-auth-transfer-offset 'admit-seen a start rank outs))
                  (equal d (fq468-auth-transfer-offset 'dispatch-seen a start rank outs))
                  (unsigned-byte-p 18 address)
                  (fq468-auth-request-history-clock admit envs outs)
                  (fq468-auth-request-head-agrees admit outs)
                  (fq468-auth-request-history-window dispatch-clocks (+ 2 admit) envs outs)
                  (fq468-auth-request-history-clock dispatch envs outs)
                  (fq468-auth-response-history-clock dispatch envs outs)
                  (fq468-auth-response-history-window retire-clocks (+ 2 dispatch) envs outs)
                  (fq468-auth-response-history-clock retire envs outs))
             (and (fq468-auth-admission-to-dispatch-window dispatch-clocks admit envs outs)
                  (fq468-auth-dispatch-to-response-head-window retire-clocks dispatch envs outs)
                  (equal (fq468-after-clocks dispatch-clocks (+ 2 admit)) dispatch)
                  (equal (fq468-after-clocks retire-clocks (+ 2 dispatch)) retire)
                  (equal (fq468-auth-request-head-pin 'head-seen dispatch outs) address)
                  (equal (fq468-auth-response-pin 'source retire outs)
                         (logapp 2 (fq468-auth-response-pin 'bank-seen dispatch outs)
                                   (fq468-auth-response-pin 'metadata-seen dispatch outs))))))
  :hints (("Goal"
           :use (fq468-g50-embedding-reply-selects-one-ordered-shell-owned-model-transaction
                 fq468-g50-owner-and-auth-service-start-empty-together
                 (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
                   (n a) (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-auth-retirement-derives-the-ordered-transaction-windows
                   (n a) (a b) (k (+ 2 k)))
                 (:instance fq468-g50-tracked-admission-address-reaches-the-dispatch-register
                   (k (fq468-after-clocks b (+ 2 k))) (n (- (- d b) 1)))
                 (:instance fq468-g50-tracked-response-head-uses-the-dispatch-bank-and-metadata-flag
                   (k (fq468-after-clocks d (+ 2 k))) (n (- (- a d) 1))))
           :in-theory (e/d (fq468-embedding-reply-epoch)
                           (fq468-clock fq468-model-accounting-release-fsm-constraints fq468-outputs fq468-after-clocks
                            fq468-auth-transfer-offset fq468-auth-transfer-count fq468-model-alignment-window
                            fq468-q2-admission-offset fq468-q2-accepted fq468-auth-healthy-queue-clock fq468-auth-healthy-queue-window
                            fq468-auth-queue-control-pin fq468-auth-request-write-pin fq468-auth-request-history-clock
                            fq468-auth-request-head-agrees fq468-auth-request-history-window fq468-auth-response-history-clock
                            fq468-auth-response-history-window fq468-auth-admission-to-dispatch-window
                            fq468-auth-dispatch-to-response-head-window fq468-auth-request-head-pin fq468-auth-response-pin
                            unsigned-byte-p logapp))
           :do-not-induct t))
  :rule-classes nil)
