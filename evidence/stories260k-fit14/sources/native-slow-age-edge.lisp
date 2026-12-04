(in-package "SV")
(include-book "native-slow-model-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-slow-clock-literal-from-the-given-seven-fields
  (implies (and (bitp rst) (bitp permit) (bitp live)
                (integerp age) (integerp busy) (integerp valid) (integerp count))
   (equal
    (s14-slow-clock-literal-next rootp
      (list (cons "reset" rst) (cons "permit" permit) (cons "live" live) (cons "age" age)
            (cons "busy" busy) (cons "valid" valid) (cons "iteration" count)))
    (if (and (equal rst 1) (equal permit 1))
        (acl2::m5d-slow-age-clock (if rootp 22 63) busy valid count
           (and (equal live 1) (equal age 2)) (and (equal live 1) (equal age 127)))
        '(0 0 0))))
  :hints (("Goal" :in-theory (e/d (s14-slow-clock-literal-next svex-env-lookup 4vec-fix bitp)
                                    (acl2::m5d-slow-age-clock))
                    :do-not-induct t))))

(defthmd s14-each-qualified-real-edge-follows-the-old-or-restarted-iterative-deadline
 (b* ((view (m5d-vg-cursor-view prior))
      (env (s14-public-native-base rst rx prior))
      (permit (s14-public-real-permit prior rst rx))
      (engine (if rootp :isqrt :div))
      (selected (acl2::m5d-slow-engine-selected engine view))
      (controls (s14-fitted-slow-control-view rootp prior))
      (age (nth 3 view))
      (next (s14-fitted-slow-control-view rootp (s14-public-native-high prior rst rx))))
  (implies (and (booleanp rootp) (bitp rst) (bitp rx) (bitp permit)
                (s14-cursor-slow-control-inputs-known env)
                (unsigned-byte-p 7 age) (equal (nth 1 view) 0)
                (implies (equal (car view) 1)
                  (acl2::m5d-hardware-coordinate-p (nth 2 view) (nth 7 view) (nth 8 view) (nth 9 view)))
                (acl2::m5d-slow-model-cursor-status engine view controls))
   (equal next
    (if (and (equal rst 1) (equal permit 1))
        (acl2::m5d-slow-age-clock (if rootp 22 63) (nth 0 controls) (nth 1 controls) (nth 2 controls)
                                 (and selected (equal age 2)) (and selected (equal age 127)))
        '(0 0 0)))))
 :hints (("Goal"
   :use (s14-old-age-model-qualifies-the-actual-iterative-parameters
         s14-physical-slow-controls-advance-the-literal-program-age
         s14-actual-iterative-transition-arguments-are-the-real-pins-and-prior-words
         (:instance s14-slow-clock-literal-from-the-given-seven-fields
            (permit (s14-public-real-permit prior rst rx))
            (live (if (acl2::m5d-slow-engine-selected (if rootp :isqrt :div) (m5d-vg-cursor-view prior)) 1 0))
            (age (nth 3 (m5d-vg-cursor-view prior)))
            (busy (nth 0 (s14-fitted-slow-control-view rootp prior)))
            (valid (nth 1 (s14-fitted-slow-control-view rootp prior)))
            (count (nth 2 (s14-fitted-slow-control-view rootp prior))))
         (:instance acl2::m5d-slow-age-status-is-legal-and-ready-at-issue
            (acl2::digits (if rootp 23 64))
            (acl2::active (acl2::m5d-slow-engine-selected (if rootp :isqrt :div) (m5d-vg-cursor-view prior)))
            (acl2::age (nth 3 (m5d-vg-cursor-view prior)))
            (acl2::busy (nth 0 (s14-fitted-slow-control-view rootp prior)))
            (acl2::valid (nth 1 (s14-fitted-slow-control-view rootp prior)))
            (acl2::count (nth 2 (s14-fitted-slow-control-view rootp prior)))))
   :in-theory (union-theories '(s14-slow-sampled-argument-record acl2::m5d-slow-model-cursor-status
                 bitp unsigned-byte-p integer-range-p (:e equal) (:e <))
                    (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

