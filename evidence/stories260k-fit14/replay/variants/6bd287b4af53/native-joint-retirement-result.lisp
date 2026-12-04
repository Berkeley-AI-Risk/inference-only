; Apply the all-site retirement theorem to the physical state of a recorded slot.
(in-package "SV")

(include-book "native-joint-retirement-inputs" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; All these conditions concern the selected engine at ISSUE. The recorded
; window supplies the subsequent physical clocks and their hold and tick counts.
(defund s14-sampled-retirement-engine-inputs-p
    (issue rx pc i j k ell pos ram rom tape even-prior even-edges even-rx)
  (b* ((env (s14-public-native-base 1 rx issue))
       (decoded (s14-selected-entry-decoded-op pc i j k ell pos)))
    (cond ((member-equal pc *s14-fast-certified-sites*)
           (and (implies (equal (car (s14-progress-decode pc pos)) 2)
                  (s14-reached-short-exp-return-p issue rx))
                (s14-reached-arithmetic-tests-pass-p
                  (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                (implies (member-equal pc '(29 37 38 39))
                  (s14-rotary-even-issue-supplies-retained-b-p pc even-prior even-edges even-rx issue))
                (s14-physical-issue-source-domain pc (s14-fast-age-two-payload env))))
          ((member-equal pc *s14-native-product-clock-sites*)
           (and (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1)
                (s14-mapped-multiply-operands-fit (s14-routed-product-kind pc)
                  (s14-m1-multiply-source-words decoded ram rom tape))))
          ((member-equal pc (append *s14-root-sites* *s14-div-sites*))
           (b* ((rootp (s14-iterative-root-site-p pc))
                (args (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape)))
             (and (s14-reached-iterative-idle-p rootp issue)
                  (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)
                  (if rootp (unsigned-byte-p 45 (cadar args))
                    (and (signed-byte-p 64 (cadar args))
                         (unsigned-byte-p 64 (cadadr args)) (posp (cadadr args)))))))
          (t nil))))

(defthmd s14-recorded-slot-with-reached-intake-supplies-the-actual-retirement-word
  (b* (((list entry & samples) witness)
       (r0 (car samples)) (r1 (cadr samples)) (r2 (caddr samples))
       (issue (s14-intake-age-two-state entry r0 r1))
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (s14-fitted-slot-history-p witness prior ref)
                  (s14-reached-arithmetic-interval-p prior (list rx))
                  (s14-intake-transaction-prefix-p entry r0 r1 r2 pc i j k ell pos limit ram rom tape)
                  (s14-sampled-retirement-engine-inputs-p issue r2 pc i j k ell pos ram rom tape
                    even-prior even-edges even-rx))
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
             (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
  :hints (("Goal"
    :use (s14-sampled-slot-supplies-the-fitted-retirement-clock-and-engine-window
          s14-intake-write-clock-uses-the-retained-original-transaction
          (:instance s14-intake-actual-service-retirement-samples-the-retained-original-word
            (entry (car witness))
            (r0 (car (caddr witness))) (r1 (cadr (caddr witness))) (r2 (caddr (caddr witness)))
            (ticks (take (s14-retirement-tick-count (nth 2 (m5d-vg-cursor-view prior)))
                         (cdddr (caddr witness))))
            (holds (nthcdr (s14-retirement-tick-count (nth 2 (m5d-vg-cursor-view prior)))
                           (cdddr (caddr witness))))))
    :in-theory (union-theories '(s14-intake-service-retirement-inputs-p
          s14-intake-retirement-inputs-p s14-sampled-retirement-engine-inputs-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
