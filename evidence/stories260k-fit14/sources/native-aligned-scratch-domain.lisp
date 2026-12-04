; The running service proves the ordinary address domain before the numerical
; readiness test. This avoids assuming a completed storage step to derive it.
(in-package "SV")

(include-book "native-joint-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-aligned-running-state-proves-the-fitted-scratch-address-domain
  (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                (equal (acl2::m5ds-phase pins ref) :run))
    (s14-scratch-board-address-domain prior (cadr pins)))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
            (rx (cadr pins)))
          (:instance s14-legal-released-service-types-all-physical-scratch-address-counters
            (rx (cadr pins)))
          (:instance s14-fitted-progress-domain-supplies-the-ordinary-scratch-address-domain
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
         s14-scratch-board-address-domain s14-scratch-board-coordinate
         s14-joint-service-agrees m5ds-cursor-cache-and-tape
         m5ds-cache-engine-invariant m5d-active-state-p m5d-canonical-running
         car-cons cdr-cons (:e equal) (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
