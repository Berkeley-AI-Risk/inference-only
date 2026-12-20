(in-package "SV")

(include-book "embedding-model-retirement-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-shell-ordinals" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-reader-request-service" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Measure departures after the arrival edge and before the selected pop.
; A concurrent departure on the arrival edge has already left the FIFO.
(defund fq468-shell-counted-retirement-window (kind n k envs outs)
  (let* ((first (+ 2 k))
         (end (fq468-after-clocks n first))
         (pending (fq468-q2-pending kind k outs)))
    (and (fq468-q2-physical-ring-ok kind k outs)
         (fq468-q2-live-clock kind k envs outs)
         (fq468-q2-defined-queue kind pending)
         (fq468-q2-window kind n first envs outs)
         (equal (len (fq468-q2-accepted kind t n first outs))
                (- (len pending) (fq468-q2-pin kind 'pop-seen k outs)))
         (fq468-q2-live-clock kind end envs outs)
         (equal (fq468-q2-pin kind 'pop-seen end outs) 1))))

(local (defthm fq468-counted-shell-retirement-with-a-push-supplies-the-tracked-window
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (equal (fq468-q2-pin kind 'push-seen k outs) 1)
                  (fq468-shell-counted-retirement-window kind n k envs outs))
             (fq468-q2-admitted-record-retires kind n k envs outs)))
  :hints (("Goal"
           :use fq468-g50-pop-count-and-live-head-identify-a-tracked-shell-retirement
           :in-theory (e/d (fq468-shell-counted-retirement-window)
                           (fq468-outputs fq468-q2-pin fq468-after-clocks fq468-q2-pending fq468-q2-accepted
                            fq468-q2-window fq468-q2-admitted-record-retires fq468-q2-live-clock
                            fq468-q2-defined-queue fq468-q2-physical-ring-ok))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-counted-shell-request-enters-the-authenticated-service
  (let* ((outs (fq468-outputs envs initst))
         (admit (fq468-after-clocks n (+ 2 k))))
    (implies (and (fq468-embedding-reader-request-clock k envs outs)
                  (fq468-shell-counted-retirement-window :request n k envs outs)
                  (fq468-shell-service-request-clock admit envs outs))
             (and (fq468-q2-admitted-record-retires :request n k envs outs)
                  (equal (fq468-auth-queue-control-pin 'admit-seen admit outs) 1)
                  (equal (fq468-owner-pin 'layer-seen admit outs) 0)
                  (equal (fq468-auth-request-write-pin 'address-seen admit outs)
                         (fq468-embedding-memory-pin 'req-address-seen k outs)))))
  :hints (("Goal"
           :use (fq468-g50-accepted-owned-embedding-request-enters-the-shell-fifo
                 fq468-g50-tracked-embedding-request-reaches-the-model-service-with-its-address
                 (:instance fq468-counted-shell-retirement-with-a-push-supplies-the-tracked-window (kind :request)))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-embedding-reader-request-clock
                               fq468-shell-counted-retirement-window fq468-shell-service-request-clock
                               fq468-q2-admitted-record-retires fq468-auth-queue-control-pin fq468-owner-pin
                               fq468-auth-request-write-pin fq468-embedding-memory-pin fq468-q2-pin)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-counted-shell-response-reaches-the-embedding-reader
  (let* ((outs (fq468-outputs envs initst))
         (response (fq468-after-clocks owner-clocks (+ 2 k)))
         (accept (fq468-after-clocks fifo-clocks (+ 2 response))))
    (implies (and (fq468-shell-service-request-clock k envs outs)
                  (fq468-owner-request-reaches-response-head owner-clocks k envs outs)
                  (fq468-shell-service-response-clock response envs outs)
                  (fq468-shell-counted-retirement-window :response fifo-clocks response envs outs)
                  (fq468-embedding-reader-reply-clock accept envs outs))
             (and (fq468-q2-admitted-record-retires :response fifo-clocks response envs outs)
                  (equal (fq468-embedding-memory-pin 'reader-rsp-valid accept outs) 1)
                  (equal (fq468-embedding-memory-pin 'rsp-ready-seen accept outs) 1)
                  (equal (fq468-embedding-memory-pin 'reader-fault accept outs)
                         (fq468-model-service-pin 'response-fault response outs))
                  (equal (fq468-embedding-memory-pin 'reader-data accept outs)
                         (fq468-model-service-pin 'response-data response outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-model-response-of-a-tracked-shell-request-enters-the-shell-fifo (n owner-clocks))
                 (:instance fq468-counted-shell-retirement-with-a-push-supplies-the-tracked-window
                   (kind :response) (n fifo-clocks) (k (fq468-after-clocks owner-clocks (+ 2 k))))
                 fq468-g50-model-service-reply-reaches-the-embedding-reader-through-the-shell)
           :in-theory (e/d (fq468-shell-counted-retirement-window)
                           (fq468-outputs fq468-after-clocks fq468-shell-service-request-clock
                            fq468-shell-service-response-clock fq468-owner-request-reaches-response-head
                            fq468-embedding-reader-reply-clock fq468-q2-admitted-record-retires
                            fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-q2-pin fq468-q2-incoming
                            fq468-q2-defined-queue fq468-q2-pending fq468-q2-window fq468-q2-accepted
                            fq468-embedding-memory-pin fq468-model-service-pin))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-canonical-authenticated-shell-transaction-reaches-the-reader
  (let* ((outs (fq468-outputs envs initst))
         (admit (fq468-after-clocks a k))
         (retire (fq468-after-clocks n k))
         (accept (fq468-after-clocks response-clocks (+ 2 retire)))
         (owner-clocks (- (- n a) 1))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs)))
    (implies (and (natp n) (natp k)
                  (equal a (fq468-auth-transfer-offset 'admit-seen n k rank outs))
                  (equal admit (fq468-after-clocks request-clocks (+ 2 request)))
                  (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-window n k envs outs)
                  (fq468-auth-healthy-queue-clock retire envs outs)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                  (fq468-embedding-reader-request-clock request envs outs)
                  (fq468-shell-counted-retirement-window :request request-clocks request envs outs)
                  (fq468-shell-service-request-clock admit envs outs)
                  (fq468-shell-service-response-clock retire envs outs)
                  (fq468-shell-counted-retirement-window :response response-clocks retire envs outs)
                  (fq468-embedding-reader-reply-clock accept envs outs))
             (and (fq468-q2-admitted-record-retires :request request-clocks request envs outs)
                  (fq468-owner-request-reaches-response-head owner-clocks admit envs outs)
                  (equal (fq468-after-clocks owner-clocks (+ 2 admit)) retire)
                  (fq468-q2-admitted-record-retires :response response-clocks retire envs outs)
                  (equal (fq468-auth-request-write-pin 'address-seen admit outs)
                         (fq468-embedding-memory-pin 'req-address-seen request outs))
                  (equal (fq468-owner-pin 'layer-seen admit outs) 0)
                  (equal (fq468-embedding-memory-pin 'reader-rsp-valid accept outs) 1)
                  (equal (fq468-embedding-memory-pin 'rsp-ready-seen accept outs) 1)
                  (equal (fq468-embedding-memory-pin 'reader-fault accept outs)
                         (fq468-model-service-pin 'response-fault retire outs))
                  (equal (fq468-embedding-memory-pin 'reader-data accept outs)
                         (fq468-model-service-pin 'response-data retire outs)))))
  :hints (("Goal"
           :use (fq468-g50-authenticated-retirement-matches-the-admitted-owner
                 (:instance fq468-g50-counted-shell-request-enters-the-authenticated-service
                   (k request) (n request-clocks))
                 (:instance fq468-g50-counted-shell-response-reaches-the-embedding-reader
                   (k (fq468-after-clocks a k)) (owner-clocks (- (- n a) 1)) (fifo-clocks response-clocks)))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-auth-transfer-count fq468-auth-transfer-offset
                               fq468-auth-queue-control-pin fq468-g50-owner-ring-ok fq468-model-aligned-occupancy
                               fq468-model-alignment-window fq468-auth-healthy-queue-clock
                               fq468-embedding-reader-request-clock fq468-shell-counted-retirement-window
                               fq468-shell-service-request-clock fq468-shell-service-response-clock
                               fq468-embedding-reader-reply-clock fq468-owner-request-reaches-response-head
                               fq468-q2-admitted-record-retires
                               fq468-owner-pin fq468-auth-request-write-pin fq468-embedding-memory-pin
                               fq468-model-service-pin logbitp)
           :do-not-induct t))
  :rule-classes nil)
