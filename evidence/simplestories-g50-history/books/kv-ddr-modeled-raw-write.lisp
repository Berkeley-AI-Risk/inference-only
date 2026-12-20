(in-package "SV")

(include-book "kv-ddr-app-write-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-shared-write-acknowledgment" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-kv-modeled-write-address-and-data-appear-at-the-raw-ddr-transfer
  (let* ((outs (fq468-outputs envs initst))
         (capture (+ start (* 2 n) (* 2 gap)))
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
         (pending-data (fq468-kv-ddr-app-endpoint-write-pin 'data-seen shared-admit outs))
         (layer (fq468-kv-write-shadow-pin 'layer-seen capture outs))
         (position (fq468-kv-write-shadow-pin 'position-seen capture outs))
         (head (fq468-kv-write-native-pin 'head-seen capture outs))
         (word (fq468-kv-write-native-pin 'word-seen capture outs))
         (epoch (fq468-kv-ddr-write-admission-pin 'epoch-seen issue outs))
         (reference (fq468-kv-write-reference-data
                     head word (fourth key-source) (fourth value-source)
                     (fq468-kv-write-model-exponents key-source)
                     (fq468-kv-write-model-exponents value-source))))
    (implies (and (natp stalls) (natp capture) (natp transport) (natp endpoint-stalls)
                  (fq468-kv-write-model-offer-clock n start gap key-source value-source envs outs)
                  (fq468-kv-write-root-clock capture envs outs)
                  (fq468-kv-write-native-typed-clock capture envs outs)
                  (equal (fq468-kv-write-root-pin 'terminal-seen capture outs) 0)
                  (equal (fq468-kv-write-guard-pin 'write-ready capture outs) 1)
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
                  (fq468-kv-ddr-shared-app-acknowledgment-clock accept envs outs))
             (and (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-fire raw outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-write raw outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address raw outs)
                         (fq468-kv-write-shadow-address layer position head word))
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data raw outs) reference)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'valid-seen (+ 2 accept) outs) 1)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'epoch-seen (+ 2 accept) outs) epoch)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'fault-seen (+ 2 accept) outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-kv-modeled-write-reaches-the-actual-app-ddr-endpoint
                 (:instance fq468-g50-kv-app-write-acknowledges-the-same-record-taken-at-raw-ddr
                   (k shared-admit)
                   (epoch (fq468-kv-ddr-app-endpoint-write-pin 'epoch-seen shared-admit (fq468-outputs envs initst)))
                   (address (fq468-kv-ddr-app-endpoint-write-pin 'address-seen shared-admit (fq468-outputs envs initst)))
                   (data (fq468-kv-ddr-app-endpoint-write-pin 'data-seen shared-admit (fq468-outputs envs initst))))
                 (:instance fq468-g50-kv-app-endpoint-write-acceptance-publishes-the-matching-success
                   (k (+ 8 start (* 2 n) (* 2 gap) (* 2 stalls) (* 2 transport) (* 2 endpoint-stalls)))))
           :in-theory
           (disable fq468-outputs fq468-kv-write-model-offer-clock fq468-kv-write-root-clock
                    fq468-kv-write-native-typed-clock fq468-kv-write-root-pin fq468-kv-write-guard-pin
                    fq468-kv-guard-write-captured-clock fq468-kv-guard-owned-write-window
                    fq468-kv-guard-boundary-write-clock fq468-kv-ddr-write-admission-clock
                    fq468-kv-guard-boundary-pin fq468-kv-ddr-write-admission-pin
                    fq468-kv-write-native-pin fq468-kv-write-shadow-pin fq468-kv-ddr-addressed-write-packet
                    fq468-kv-write-reference-data fq468-kv-write-model-exponents fq468-kv-write-shadow-address
                    fq468-kv-ddr-request-source-clock fq468-kv-ddr-request-source-pin
                    fq468-kv-ddr-request-destination-pin fq468-kv-ddr-request-core-edge
                    fq468-kv-ddr-request-slot-hold-window fq468-kv-ddr-request-read-hold-window
                    fq468-kv-ddr-request-prefetch-clock fq468-kv-ddr-app-addressed-write-fields
                    fq468-kv-ddr-app-fifo-capture-clock fq468-kv-ddr-app-write-wait-window
                    fq468-kv-ddr-app-endpoint-ready-clock fq468-kv-ddr-request-destination-clock
                    fq468-kv-ddr-request-app-edge fq468-kv-ddr-app-endpoint-write-clock
                    fq468-kv-ddr-app-endpoint-write-pin fq468-kv-ddr-shared-app-admission-clock
                    fq468-kv-ddr-shared-queue-admit-clock fq468-kv-ddr-shared-queue-hold-window
                    fq468-kv-ddr-shared-queue-contact-clock fq468-kv-ddr-shared-command-take-clock
                    fq468-kv-ddr-shared-command-hold-window fq468-kv-ddr-shared-raw-write-clock
                    fq468-kv-ddr-shared-write-return-clock fq468-kv-ddr-app-write-offer-state
                    fq468-kv-ddr-shared-app-acknowledgment-clock fq468-kv-ddr-shared-backend-pin
                    fq468-kv-ddr-response-app-packet-pin unsigned-byte-p loghead)
           :do-not-induct t))
  :rule-classes nil)
