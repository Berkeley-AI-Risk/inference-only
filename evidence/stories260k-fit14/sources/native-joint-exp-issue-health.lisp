; Apply the checked fitted health guard to a live age-two EXP response.
(in-package "SV")

(include-book "native-joint-exp-issue-valid" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-the-original-lookup-has-the-exact-fitted-opcode-two
   (equal (s14-op-code :lut *s14-operation-order*) 2)
   :hints (("Goal" :in-theory (enable s14-op-code)))))

(defthmd s14-valid-safe-exp-response-satisfies-the-fitted-lookup-issue-health
  (b* ((view (m5d-vg-cursor-view prior)) (age (nth 3 view)) (rx (cadr pins)))
    (implies (and (bitp rx)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (equal age 2)
                  (equal (caar (acl2::s14-cold-current-decode ref)) :lut)
                  (s14-live-original-lookup-response-valid-p prior ref)
                  (s14-exp-physical-response-range-safe prior))
      (m5d-vg-healthy-contacts prior rx)))
  :hints (("Goal"
    :use ((:instance s14-delayed-physical-engine-status-clauses-imply-the-cursor-health-guard
            (rx (cadr pins)))
          s14-running-original-lookup-opcode-is-the-fitted-template-operation
          s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-the-original-lookup-has-the-exact-fitted-opcode-two
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance s14-current-busy-fault-and-age-terms-read-the-delay-registers
            (rst 1) (rx (cadr pins)))
          (:instance s14-actual-active-op-decode-selects-the-original-m1-source-operation
            (rst 1) (rx (cadr pins)))
          (:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin
            (rst 1) (rx (cadr pins)) (field "exp_valid"))
          (:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin
            (rst 1) (rx (cadr pins)) (field "exp_range"))
          (:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin
            (rst 1) (rx (cadr pins)) (field "endpoint_select_q"))
          (:instance s14-real-exp-response-word-is-identical-with-either-following-pin
            (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          acl2::m5d-live-coordinate-p acl2::m5ds-exclusive-reference-owner-p
          s14-cursor-physical-engine-health s14-cursor-engine-health-clauses
          s14-live-original-lookup-response-valid-p s14-exp-physical-response-range-safe
          (:e member-equal) (:e equal) true-listp posp car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
