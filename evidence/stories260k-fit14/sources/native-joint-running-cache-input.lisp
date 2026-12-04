; The remaining running-cache data premise concerns only the two cache store
; instructions and can consume the algebraically established fitted writeback.
(in-package "SV")

(include-book "native-joint-cache-ports" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-cache-store-value" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-aligned-running-service-needs-only-healthy-arithmetic-and-matched-cache-writeback
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (m5d-rkv-healthy-clock prior rx)
                  (implies (m5d-rkv-store-event pc age)
                    (equal (s14-native-store-result-projection 64 snapshot)
                           (loghead 64 (nth 3 (acl2::m5d-inflight rom ref))))))
      (m5ds-running-storage-and-health rom prior ref rx)))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-legal-public-state-types-every-fitted-cache-write-port (rx (cadr pins)))
          (:instance s14-original-native-result-on-cache-writeback-supplies-the-required-cache-store-value
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (ram (acl2::tp-get :ram ref))
            (tape (acl2::tp-get :tape ref)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment m5ds-running-storage-and-health
                m5d-vg-cursor-view s14-public-read-fields endp (:e endp) (:e consp)
                nth (:e nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
