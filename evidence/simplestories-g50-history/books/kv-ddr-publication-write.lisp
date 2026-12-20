(in-package "SV")

(include-book "kv-ddr-modeled-raw-write" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-ordered-write-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-model-publication-from-staging" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; Each accepted guard request carries its own app admission and stall
; lengths. The app and core observations are from the same RTL trace.
(defund fq468-kv-ddr-publication-raw-sample (witness)
  (+ 4 (cdr (assoc-eq :shared-admit witness))
     (* 2 (cdr (assoc-eq :arbitration-waits witness)))
     (* 2 (cdr (assoc-eq :raw-waits witness)))))

(defund fq468-kv-ddr-publication-transport (witness capture envs outs)
  (let* ((stalls (cdr (assoc-eq :guard-stalls witness)))
         (transport (cdr (assoc-eq :request-transport witness)))
         (endpoint-stalls (cdr (assoc-eq :endpoint-stalls witness)))
         (shared-admit (cdr (assoc-eq :shared-admit witness)))
         (arbitration-waits (cdr (assoc-eq :arbitration-waits witness)))
         (raw-waits (cdr (assoc-eq :raw-waits witness)))
         (first-owned (+ 2 capture))
         (issue (+ first-owned (* 2 stalls)))
         (pointer (fq468-kv-ddr-request-source-pin 'pointer-seen issue outs))
         (prefetch (+ 2 issue (* 2 transport)))
         (offered (+ 2 prefetch))
         (saved (+ 2 offered))
         (accept (+ saved (* 2 endpoint-stalls)))
         (take (+ 2 shared-admit (* 2 arbitration-waits)))
         (raw (+ 2 take (* 2 raw-waits)))
         (reply (+ 2 raw))
         (waits (+ 4 arbitration-waits raw-waits))
         (pending-epoch (fq468-kv-ddr-app-endpoint-write-pin 'epoch-seen shared-admit outs))
         (pending-address (fq468-kv-ddr-app-endpoint-write-pin 'address-seen shared-admit outs))
         (pending-data (fq468-kv-ddr-app-endpoint-write-pin 'data-seen shared-admit outs)))
    (and (natp stalls) (natp capture) (natp transport) (natp endpoint-stalls)
         (fq468-kv-guard-write-captured-clock capture envs outs)
         (fq468-kv-guard-owned-write-window stalls first-owned envs outs)
         (fq468-kv-guard-boundary-write-clock issue envs outs)
         (fq468-kv-ddr-write-admission-clock issue envs outs)
         (equal (fq468-kv-guard-boundary-pin 'request-ready issue outs) 1)
         (fq468-kv-ddr-request-source-clock issue envs outs)
         (equal (fq468-kv-ddr-request-core-edge issue envs) 1)
         (equal (fq468-kv-ddr-request-destination-pin 'pointer-seen issue outs) pointer)
         (fq468-kv-ddr-request-slot-hold-window transport (loghead 2 pointer) (+ 2 issue) envs outs)
         (fq468-kv-ddr-request-read-hold-window (+ 1 transport) issue envs outs)
         (fq468-kv-ddr-request-prefetch-clock prefetch envs outs)
         (fq468-kv-ddr-app-fifo-capture-clock offered envs outs)
         (fq468-kv-ddr-app-write-wait-window endpoint-stalls saved envs outs)
         (fq468-kv-ddr-app-endpoint-ready-clock accept envs outs)
         (fq468-kv-ddr-request-destination-clock accept envs outs)
         (equal (fq468-kv-ddr-request-app-edge accept envs) 1)
         (natp shared-admit) (natp arbitration-waits) (natp raw-waits)
         (equal accept (+ 2 reply))
         (fq468-kv-ddr-shared-app-admission-clock shared-admit envs outs)
         (fq468-kv-ddr-shared-queue-admit-clock shared-admit envs outs)
         (fq468-kv-ddr-shared-queue-hold-window arbitration-waits (+ 2 shared-admit) envs outs)
         (fq468-kv-ddr-shared-queue-contact-clock take envs outs)
         (fq468-kv-ddr-shared-command-take-clock take envs outs)
         (fq468-kv-ddr-shared-command-hold-window raw-waits (+ 2 take) envs outs)
         (fq468-kv-ddr-shared-raw-write-clock raw envs outs)
         (fq468-kv-ddr-shared-write-return-clock reply envs outs)
         (fq468-kv-ddr-app-write-offer-state pending-epoch pending-address pending-data shared-admit outs)
         (unsigned-byte-p 1 pending-epoch) (unsigned-byte-p 19 pending-address)
         (unsigned-byte-p 256 pending-data)
         (equal (fq468-kv-ddr-request-destination-pin 'valid-seen shared-admit outs) 1)
         (unsigned-byte-p 318 (fq468-kv-ddr-request-destination-pin 'data-seen shared-admit outs))
         (fq468-kv-ddr-app-write-wait-window waits shared-admit envs outs)
         (fq468-kv-ddr-shared-app-acknowledgment-clock accept envs outs)
         (equal (fq468-kv-ddr-request-app-edge raw envs) 1)
         (equal (fq468-kv-ddr-shared-raw-ready raw envs) 1))))

(defund fq468-kv-ddr-publication-observed-word (witness envs outs)
  (let ((raw (fq468-kv-ddr-publication-raw-sample witness)))
    (and (fq468-kv-ddr-raw-write-transfer raw envs outs)
         (cons (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address raw outs)
               (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data raw outs)))))

(defthm fq468-g50-guard-accepted-model-word-reaches-the-actual-ddr-write
  (let* ((outs (fq468-outputs envs initst))
         (capture (+ start (* 2 n) (* 2 gap)))
         (raw (fq468-kv-ddr-publication-raw-sample witness))
         (descriptor (fq468-kv-write-guard-descriptor capture outs))
         (data (fq468-kv-write-guard-pin 'write-data capture outs)))
    (implies (and (fq468-kv-write-model-offer-clock n start gap key-source value-source envs outs)
                  (fq468-kv-write-root-clock capture envs outs)
                  (fq468-kv-write-native-typed-clock capture envs outs)
                  (equal (fq468-kv-write-root-pin 'terminal-seen capture outs) 0)
                  (fq468-kv-write-guard-takes-request capture outs)
                  (fq468-kv-ddr-publication-transport witness capture envs outs))
             (and (natp raw) (< capture raw)
                  (equal (fq468-kv-ddr-publication-observed-word witness envs outs)
                         (cons (fifth descriptor) data)))))
  :hints (("Goal"
           :use (fq468-g50-kv-integrity-guard-accepts-the-modeled-typed-record
                 (:instance fq468-g50-kv-shared-backend-takes-the-queue-write-to-raw-ddr-and-returns-ready
                   (k (+ 2 (cdr (assoc-eq :shared-admit witness))
                           (* 2 (cdr (assoc-eq :arbitration-waits witness)))))
                   (stalls (cdr (assoc-eq :raw-waits witness))))
                 (:instance fq468-g50-kv-modeled-write-address-and-data-appear-at-the-raw-ddr-transfer
                   (stalls (cdr (assoc-eq :guard-stalls witness)))
                   (transport (cdr (assoc-eq :request-transport witness)))
                   (endpoint-stalls (cdr (assoc-eq :endpoint-stalls witness)))
                   (shared-admit (cdr (assoc-eq :shared-admit witness)))
                   (arbitration-waits (cdr (assoc-eq :arbitration-waits witness)))
                   (raw-waits (cdr (assoc-eq :raw-waits witness)))))
           :in-theory (e/d (fq468-kv-ddr-publication-transport fq468-kv-ddr-publication-raw-sample
                            fq468-kv-ddr-publication-observed-word fq468-kv-ddr-raw-write-transfer
                            fq468-kv-ddr-raw-transfer fq468-kv-write-guard-takes-request)
                           ((tau-system) fq468-outputs fq468-kv-write-model-offer-clock
                            fq468-kv-write-root-clock fq468-kv-write-native-typed-clock
                            fq468-kv-write-guard-pin fq468-kv-write-guard-descriptor
                            fq468-kv-write-native-pin fq468-kv-write-root-pin fq468-kv-write-shadow-pin
                            fq468-kv-write-reference-data fq468-kv-write-model-exponents fq468-kv-write-shadow-address
                            fq468-kv-ddr-shared-backend-pin fq468-kv-ddr-shared-raw-ready
                            fq468-kv-guard-boundary-pin loghead assoc-eq
                            fq468-kv-ddr-request-app-edge fq468-kv-ddr-response-app-packet-pin))
           :do-not-induct t))
  :rule-classes nil)
