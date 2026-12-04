(in-package "SV")
(include-book "native-slow-mask-successor" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-slow-clock-reset-view" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-divider-status" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(defun s14-iterative-status-fields (rows)
  (if (endp rows) nil
    (if (member-equal (caar rows) '("clear-skew" "rx-edge" "rx-supply"
                                  "service-static-data" "divider-iteration" "root-iteration"))
        (s14-iterative-status-fields (cdr rows))
      (cons (car rows) (s14-iterative-status-fields (cdr rows))))))

(defconst *s14-iterative-status-masks*
  (s14-public-width-masks (s14-iterative-status-fields *s14-cursor-slow-status-fields*)))

(defconst *s14-iterative-cursor-successor-masks*
  (intersection-equal *s14-cursor-additional-status-masks* *s14-iterative-status-masks*))

; Subtract the iterative rows from the same mask that #382 uses after
; removing the two raw EXP rows. The remaining consumers can use this
; constant to supply their portion of that mask.
(defconst *s14-cursor-status-after-iterative-and-raw-exp-masks*
  (set-difference-equal
   (remove-assoc-equal (s14-public-register-key '("core" "exponential" . "range_fault_o_5"))
    (remove-assoc-equal (s14-public-register-key '("core" "exponential" . "n217_6"))
                        *s14-cursor-additional-status-masks*))
   *s14-iterative-cursor-successor-masks*))

(assert-event
 (and (equal (len *s14-iterative-status-masks*) 15)
      (equal *s14-slow-observed-extra-masks*
             (list (cons (s14-public-register-key '("core" "divider" . "divide_by_zero_q")) 1)
                   (cons (s14-public-register-key '("core" "root" . "iteration_q")) 31)
                   (cons (s14-public-register-key '("core" "divider" . "iteration_q")) 63)))
      (subsetp-equal *s14-iterative-cursor-successor-masks*
                     *s14-non-exp-cursor-additional-status-masks*)))

(defund s14-iterative-registers-known (prior)
  (and (svex-env-check-boolmasks *s14-iterative-status-masks* prior)
       (s14-slow-extra-registers-known prior)))

(local
 (defthmd s14-iterative-mask-member-passes-the-check
   (implies (and (member-equal pair masks) (svar-p (car pair)) (consp pair)
                 (svex-env-check-boolmasks masks env))
     (4vec-boolmaskp (svex-env-lookup (car pair) env) (cdr pair)))
   :hints (("Goal" :induct (svex-env-check-boolmasks masks env)
     :in-theory (e/d (svex-env-check-boolmasks member-equal)
                      (svex-env-lookup 4vec-boolmaskp))))))


(local
 (defthmd s14-iterative-mask-subset-passes-the-check
   (implies (and (subsetp-equal rows masks)
                 (svex-env-check-boolmasks masks env))
     (svex-env-check-boolmasks rows env))
   :hints (("Goal" :induct (svex-env-check-boolmasks rows env)
     :in-theory (e/d (svex-env-check-boolmasks subsetp-equal)
                      (svex-env-lookup 4vec-boolmaskp)))
     ("Subgoal *1/2"
      :use ((:instance s14-iterative-mask-member-passes-the-check (pair (car rows))))))))

(defthmd s14-fitted-iterative-status-mask-preserved-at-the-real-edge
  (let* ((env (s14-public-native-base rst rx prior))
         (next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx) (s14-cursor-slow-control-inputs-known env)
                  (s14-divider-request-denominator-known env))
      (and (s14-iterative-registers-known next)
           (s14-native-non-exp-cursor-status-state-known next)
           (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next))))
  :hints (("Goal"
    :use (s14-divider-zero-is-defined-at-the-real-edge
          s14-real-next-iteration-mask-follows-once-the-divider-zero-flag-is-defined
          s14-real-next-nonexp-status-and-iteration-counts-stay-known
          s14-native-iterative-status-and-counters-stay-known
          (:instance s14-iterative-mask-subset-passes-the-check
             (rows *s14-iterative-status-masks*) (masks *s14-slow-next-mask-rows*)
             (env (s14-public-native-high prior rst rx)))
          (:instance s14-iterative-mask-subset-passes-the-check
             (rows *s14-iterative-cursor-successor-masks*) (masks *s14-iterative-status-masks*)
             (env (s14-public-native-high prior rst rx))))
    :in-theory (union-theories '(s14-iterative-registers-known
      (:e subsetp-equal) (:e s14-public-width-masks))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-iterative-status-masks-advance-with-the-public-clock
  (let* ((env (s14-public-native-base rst rx prior))
         (next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-slow-extra-registers-known prior)
                  (s14-divider-request-denominator-known env))
      (and (s14-iterative-registers-known next)
           (s14-native-non-exp-cursor-status-state-known next)
           (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next))))
  :hints (("Goal" :use (s14-fitted-iterative-status-mask-preserved-at-the-real-edge
                        s14-actual-non-exp-and-extra-iterative-bits-type-the-real-slow-control-clock)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(defconst *s14-iterative-reset-rows*
  (append *s14-iterative-status-masks* *s14-slow-observed-extra-masks*))

(local
 (defthmd s14-reset-minimum-types-the-iterative-registers
   (implies (bitp rx)
     (svex-env-check-boolmasks *s14-iterative-reset-rows* (s14-reset-state-minimum rx)))
   :hints (("Goal"
     :in-theory (union-theories '(bitp (:e svex-env-check-boolmasks) (:e s14-reset-state-minimum))
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-iterative-status-and-counters-are-binary-from-every-physical-reset
  (let ((next (s14-public-native-high prior 0 rx)))
    (implies (bitp rx)
      (and (s14-iterative-registers-known next)
           (s14-native-non-exp-cursor-status-state-known next)
           (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next)
           (equal (s14-fitted-slow-control-view nil next) '(0 0 0))
           (equal (s14-fitted-slow-control-view t next) '(0 0 0)))))
  :hints (("Goal"
    :use ((:instance s14-qualified-reset-state-is-above-computed-minimum (old prior))
          s14-reset-minimum-types-the-iterative-registers
          (:instance s14-known-control-word-masks-survive-environment-refinement
            (lower (s14-reset-state-minimum rx)) (actual (s14-reset-state-actual prior rx))
            (masks *s14-iterative-reset-rows*))
          (:instance s14-iterative-mask-subset-passes-the-check
            (rows *s14-iterative-status-masks*) (masks *s14-iterative-reset-rows*)
            (env (s14-public-native-high prior 0 rx)))
          (:instance s14-iterative-mask-subset-passes-the-check
            (rows *s14-slow-observed-extra-masks*) (masks *s14-iterative-reset-rows*)
            (env (s14-public-native-high prior 0 rx)))
          (:instance s14-iterative-mask-subset-passes-the-check
            (rows *s14-iterative-cursor-successor-masks*) (masks *s14-iterative-reset-rows*)
            (env (s14-public-native-high prior 0 rx)))
          (:instance s14-iterative-mask-subset-passes-the-check
            (rows *s14-non-exp-cursor-additional-status-masks*) (masks *s14-cursor-reset-status-masks*)
            (env (s14-public-native-high prior 0 rx)))
          s14-twenty-four-extra-fitted-status-bits-are-known-after-every-reset
          (:instance s14-physical-iterative-controls-are-zero-after-every-asserted-reset (rootp nil))
          (:instance s14-physical-iterative-controls-are-zero-after-every-asserted-reset (rootp t)))
    :in-theory (union-theories '(s14-reset-state-actual s14-public-native-high s14-iterative-registers-known
       s14-native-non-exp-cursor-status-state-known s14-slow-extra-registers-known
       (:e subsetp-equal) (:e booleanp))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-iterative-check-of-appended-masks
   (equal (svex-env-check-boolmasks (append first rest) env)
          (and (svex-env-check-boolmasks first env)
               (svex-env-check-boolmasks rest env)))
   :hints (("Goal" :induct (append first rest)
     :in-theory (e/d (svex-env-check-boolmasks)
                      (4vec-boolmaskp svex-env-lookup))))))

(defthmd s14-iterative-successor-mask-rejoins-the-non-raw-exp-cursor-status
  (implies (and (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next)
                (svex-env-check-boolmasks *s14-cursor-status-after-iterative-and-raw-exp-masks* next))
    (svex-env-check-boolmasks
     (remove-assoc-equal (s14-public-register-key '("core" "exponential" . "range_fault_o_5"))
      (remove-assoc-equal (s14-public-register-key '("core" "exponential" . "n217_6"))
                          *s14-cursor-additional-status-masks*))
      next))
  :hints (("Goal"
    :use ((:instance s14-iterative-mask-subset-passes-the-check
            (rows (remove-assoc-equal (s14-public-register-key '("core" "exponential" . "range_fault_o_5"))
                   (remove-assoc-equal (s14-public-register-key '("core" "exponential" . "n217_6"))
                                       *s14-cursor-additional-status-masks*)))
            (masks (append *s14-iterative-cursor-successor-masks*
                           *s14-cursor-status-after-iterative-and-raw-exp-masks*)) (env next))
          (:instance s14-iterative-check-of-appended-masks
            (first *s14-iterative-cursor-successor-masks*)
            (rest *s14-cursor-status-after-iterative-and-raw-exp-masks*) (env next)))
    :in-theory (union-theories '((:e subsetp-equal) s14-iterative-check-of-appended-masks
       (:e remove-assoc-equal) (:e binary-append) (:e s14-public-register-key))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
