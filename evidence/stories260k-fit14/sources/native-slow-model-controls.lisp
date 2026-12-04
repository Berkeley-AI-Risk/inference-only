(in-package "SV")
(include-book "native-slow-clock-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "slow-clock-cursor-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-slow-clock-aged-model-implies-numerical-argument-bounds
  (implies (and (booleanp rootp)
                (acl2::m5d-slow-model-cursor-status (if rootp :isqrt :div) cursor controls))
    (and (bitp (nth 0 controls)) (bitp (nth 1 controls))
         (not (and (equal (nth 0 controls) 1) (equal (nth 1 controls) 1)))
         (unsigned-byte-p (if rootp 5 6) (nth 2 controls))
         (implies (equal (nth 0 controls) 1) (<= (nth 2 controls) (if rootp 22 63)))))
  :hints (("Goal"
    :in-theory (enable acl2::m5d-slow-model-cursor-status acl2::m5d-slow-age-status bitp)
    :do-not-induct t))))

(local
 (defthmd s14-slow-clock-integer-fields-are-the-seven-explicit-arguments
  (implies (and (bitp rst) (bitp permit) (bitp live) (unsigned-byte-p 7 age)
                (bitp busy) (bitp valid) (not (and (equal busy 1) (equal valid 1)))
                (unsigned-byte-p (if rootp 5 6) count)
                (implies (equal busy 1) (<= count (if rootp 22 63))))
    (s14-slow-clock-control-inputs-typed rootp
      (list (cons "reset" rst) (cons "permit" permit) (cons "live" live) (cons "age" age)
            (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))
  :hints (("Goal" :in-theory (enable s14-slow-clock-control-inputs-typed svex-env-lookup 4vec-fix bitp)
                   :do-not-induct t))))

(local
 (defthmd s14-disjoint-iterative-flags-make-the-physical-guard-one
  (implies (and (booleanp rootp) (bitp (nth 0 (s14-fitted-slow-control-view rootp env)))
                (bitp (nth 1 (s14-fitted-slow-control-view rootp env)))
                (not (and (equal (nth 0 (s14-fitted-slow-control-view rootp env)) 1)
                          (equal (nth 1 (s14-fitted-slow-control-view rootp env)) 1))))
    (equal (svex-eval (s14-slow-projected-control-guard rootp) env) 1))
  :hints (("Goal"
     :in-theory (e/d (s14-slow-projected-control-guard s14-fitted-slow-control-view m5d-vg-test
                      svex-eval svexlist-eval svex-apply bitp 4vec-bitand 4vec-===)
                     (s14-public-previous-term (:e s14-public-previous-term)
                      s14-slow-projected-control-rows))
     :do-not-induct t))))

(defthmd s14-old-age-model-qualifies-the-actual-iterative-parameters
  (b* ((view (m5d-vg-cursor-view prior))
       (env (s14-public-native-base rst rx prior))
       (controls (s14-fitted-slow-control-view rootp prior))
       (permit (s14-public-real-permit prior rst rx)))
    (implies (and (booleanp rootp) (bitp rst) (bitp permit)
                  (unsigned-byte-p 7 (nth 3 view)) (equal (nth 1 view) 0)
                  (implies (equal (car view) 1)
                    (acl2::m5d-hardware-coordinate-p (nth 2 view) (nth 7 view) (nth 8 view) (nth 9 view)))
                  (acl2::m5d-slow-model-cursor-status (if rootp :isqrt :div) view controls))
      (and (s14-slow-clock-control-inputs-typed rootp (s14-slow-clock-argument-environment rootp env))
           (equal (svex-eval (s14-slow-projected-control-guard rootp) env) 1))))
  :hints (("Goal"
    :use ((:instance s14-slow-clock-aged-model-implies-numerical-argument-bounds
                   (cursor (m5d-vg-cursor-view prior)) (controls (s14-fitted-slow-control-view rootp prior)))
          (:instance s14-slow-clock-integer-fields-are-the-seven-explicit-arguments
               (permit (s14-public-real-permit prior rst rx))
               (live (if (acl2::m5d-slow-engine-selected (if rootp :isqrt :div) (m5d-vg-cursor-view prior)) 1 0))
               (age (nth 3 (m5d-vg-cursor-view prior))) (busy (nth 0 (s14-fitted-slow-control-view rootp prior)))
               (valid (nth 1 (s14-fitted-slow-control-view rootp prior)))
               (count (nth 2 (s14-fitted-slow-control-view rootp prior))))
          (:instance s14-disjoint-iterative-flags-make-the-physical-guard-one (env (s14-public-native-base rst rx prior)))
          s14-actual-iterative-transition-arguments-are-the-real-pins-and-prior-words
          s14-iterative-argument-view-is-the-actual-prior-busy-valid-and-count)
    :in-theory (union-theories '(s14-slow-sampled-argument-record (:e bitp))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
