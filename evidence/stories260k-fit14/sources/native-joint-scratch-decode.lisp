; Match the original instruction and its counter environment to the fitted
; scratch decoder along every running service clock.
(in-package "SV")

(include-book "native-original-decode-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-literal-decode" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (equal (acl2::m5ds-phase pins ref) :run))
    (s14-scratch-reached-cursor-agrees prior (cadr pins) ref))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-joint-running-service-reference-decodes-the-current-fitted-coordinate
          (:instance s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
            (rx (cadr pins)))
          (:instance s14-literal-original-live-decode-matches-the-fitted-instruction-and-address-counters
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-scratch-reached-cursor-agrees s14-scratch-board-instruction
         nth (:e nth) (:e zp) (:e binary-+) car-cons cdr-cons
         (:e equal) (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
