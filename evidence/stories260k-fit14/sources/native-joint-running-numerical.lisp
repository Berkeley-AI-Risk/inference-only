; Reduce running-service readiness to the fitted arithmetic exceptions,
; successor winner, and the particular cache write result bit word.
(in-package "SV")

(include-book "native-joint-running-cache-input" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-parked-numerical" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-quiet-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthm s14-qualified-running-cursor-has-the-exact-ten-field-form
   (let ((view (m5d-vg-cursor-view prior)))
     (implies (s14-progress-domain view)
       (equal view (list 1 0 (nth 2 view) (nth 3 view) (nth 4 view)
                        (nth 5 view) (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view)))))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields s14-progress-domain
         nth endp (:e nth) (:e zp) (:e binary-+) (:e equal) (:e endp) (:e consp)
         (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))
   :rule-classes nil))

(local
 (defthmd s14-running-arithmetic-base-uses-the-shared-pre-edge-sample
   (equal (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))
          (s14-public-native-pre prior 1 rx))
   :hints (("Goal"
     :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
          s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-running-status-needs-arithmetic-checks-only-at-issue-and-slow-retirement
  (let ((rx (cadr pins)) (age (nth 3 (m5d-vg-cursor-view prior))))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-cursor-status-state-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (implies (or (equal age 2) (equal age 127))
                    (m5d-vg-healthy-contacts prior rx)))
      (m5d-rkv-healthy-clock prior rx)))
  :hints (("Goal"
    :use (s14-aligned-ordinary-running-age-is-healthy-from-the-actual-binary-status
          s14-aligned-original-running-clock-has-released-physical-permit
          (:instance s14-running-cursor-mask-follows-from-native-control-and-status
            (rst 1) (rx (cadr pins)))
          (:instance s14-full-arithmetic-cursor-demand-follows-from-sampled-control-and-physical-exp-latches
            (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
         m5d-rkv-healthy-clock m5d-vg-uncancelled s14-running-arithmetic-base-uses-the-shared-pre-edge-sample
         (:e equal) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-running-clock-derives-numerical-readiness-from-healthy-controls-winner-and-cache-result
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (equal pins (list 1 rx)) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (m5d-rkv-healthy-clock prior rx)
                  (s14-native-winner-bits-known next)
                  (m5ds-terminal-winner-input pins rom prior ref)
                  (implies (m5d-rkv-store-event pc age)
                    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 (acl2::m5d-inflight rom ref))))))
      (s14-service-numerical-clock-inputs pins rom prior ref)))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-qualified-running-cursor-has-the-exact-ten-field-form
          s14-aligned-running-service-needs-only-healthy-arithmetic-and-matched-cache-writeback
          (:instance s14-native-public-control-stays-legal-on-a-healthy-running-edge
            (rx (cadr pins))
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-legal-public-state-supplies-each-core-control-mask
            (registers (s14-public-native-high prior 1 (cadr pins)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-service-numerical-clock-inputs
         m5d-rkv-healthy-clock s14-running-arithmetic-base-uses-the-shared-pre-edge-sample
         (:e equal) (:e bitp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
