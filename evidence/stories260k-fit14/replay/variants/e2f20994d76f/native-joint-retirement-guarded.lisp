; Use the sampled engine guards at ISSUE to recover the later physical result.
(in-package "SV")

(include-book "native-joint-retirement-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-retirement-fast" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-physical-selected-retirement-inputs-p (issue rx pc i j k ell pos ram rom tape)
  (if (member-equal pc *s14-fast-certified-sites*)
      (b* ((env (s14-public-native-base 1 rx issue)))
        (and (implies (equal (car (s14-progress-decode pc pos)) 2)
                      (s14-reached-short-exp-return-p issue rx))
             (equal (svex-eval (s14-fast-writeback-data-guard pc) env) 1)
             (s14-physical-issue-source-domain pc (s14-fast-age-two-payload env))))
    (s14-sampled-retirement-engine-inputs-p issue rx pc i j k ell pos ram rom tape nil nil nil)))

(local
 (defthmd s14-guarded-retirement-with-zero-ticks-uses-just-the-real-hold-samples
   (equal (s14-intake-writeback-prior entry r0 r1 r2 nil holds)
          (s14-native-arithmetic-history
           (s14-public-native-high (s14-intake-age-two-state entry r0 r1) 1 r2) holds))
   :hints (("Goal"
     :expand ((s14-native-arithmetic-history
                (s14-public-native-high (s14-intake-age-two-state entry r0 r1) 1 r2) nil))
     :in-theory (union-theories '(s14-intake-writeback-prior (:e endp)) (theory 'minimal-theory))))))

(defthmd s14-recorded-slot-with-real-selected-engine-guards-supplies-the-retirement-word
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
                  (s14-physical-selected-retirement-inputs-p issue r2 pc i j k ell pos ram rom tape))
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
             (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
  :hints (("Goal"
    :cases ((member-equal (nth 2 (m5d-vg-cursor-view prior)) *s14-fast-certified-sites*))
    :use ((:instance s14-recorded-slot-with-reached-intake-supplies-the-actual-retirement-word
               (even-prior nil) (even-edges nil) (even-rx nil))
          s14-sampled-slot-supplies-the-fitted-retirement-clock-and-engine-window
          s14-intake-write-clock-uses-the-retained-original-transaction
          s14-intake-running-service-transaction-is-the-literal-cursor-transaction
          (:instance s14-intake-slot-transaction-is-the-literal-original-cursor-transaction
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-real-fast-issue-guard-and-intake-supply-the-original-retirement-value
            (entry (car witness)) (r0 (car (caddr witness))) (r1 (cadr (caddr witness)))
            (r2 (caddr (caddr witness)))
            (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
            (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
            (holds (nthcdr (s14-retirement-tick-count (nth 2 (m5d-vg-cursor-view prior)))
                           (cdddr (caddr witness))))))
    :in-theory (union-theories '(s14-physical-selected-retirement-inputs-p
          s14-guarded-retirement-with-zero-ticks-uses-just-the-real-hold-samples
          s14-selected-entry-decoded-op binary-append
          (:e binary-append) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
