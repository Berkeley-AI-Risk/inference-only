(in-package "SV")
(include-book "source-sampler-live-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-local-draw-sum-outputs* (s03-direct-sampler-phase-written-equations 5))
(defconst *s03-local-draw-rotate-outputs* (s03-direct-sampler-phase-written-equations 6))

(local (fgl::def-fgl-thm s03-local-draw-sum-outputs-use-the-known-rng-words
  (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
    (equal (svexlist-eval *s03-local-draw-sum-outputs*
                         (list (s14-old-pin "state_lo" lo) (s14-old-pin "state_hi" hi)))
           (list 6 (acl2::ts-u64 (+ lo hi)))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-local-draw-rotate-outputs-use-the-saved-sum-and-low-word
  (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 sum))
    (equal (svexlist-eval *s03-local-draw-rotate-outputs*
                         (list (s14-old-pin "state_lo" lo) (s14-old-pin "sum_words" sum)))
           (list 7 0 (acl2::ts-u64 (+ (acl2::ts-rotl sum 17) lo)) 0)))
  :rule-classes nil))

(local (defthmd s03-local-draw-sum-environment-agrees-on-the-two-rng-words
  (svex-envs-agree (svexlist-vars *s03-local-draw-sum-outputs*)
    (s03-live-local-clock-environment saved seed index score rom)
    (list (s14-old-pin "state_lo" (nth 13 saved)) (s14-old-pin "state_hi" (nth 14 saved))))
  :hints (("Goal"
           :in-theory (enable s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin nth)))))

(local (defthmd s03-local-draw-rotate-environment-agrees-on-the-sum-and-low-word
  (svex-envs-agree (svexlist-vars *s03-local-draw-rotate-outputs*)
    (s03-live-local-clock-environment saved seed index score rom)
    (list (s14-old-pin "state_lo" (nth 13 saved)) (s14-old-pin "sum_words" (nth 15 saved))))
  :hints (("Goal"
           :in-theory (enable s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin nth)))))

(defthm stories260k-fit03-local-sampler-clock-computes-the-sum-of-the-saved-rng-words
  (let ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))
        (lo (nth 13 saved)) (hi (nth 14 saved)))
    (implies (and (equal (len saved) 18) (equal (car saved) 5)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
      (equal (s03-select-sampler-field-expressions '("phase" "sum_words") *s03-sampler-storage-names* next)
             (list 6 (acl2::ts-u64 (+ lo hi))))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates
                 s03-local-draw-sum-environment-agrees-on-the-two-rng-words
                 (:instance s03-local-draw-sum-outputs-use-the-known-rng-words (lo (nth 13 saved)) (hi (nth 14 saved)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-draw-sum-outputs*)
                            (env1 (s03-live-local-clock-environment saved seed index score rom))
                            (env2 (list (s14-old-pin "state_lo" (nth 13 saved)) (s14-old-pin "state_hi" (nth 14 saved))))))
           :in-theory (union-theories '((:e s03-live-sampler-written-fields) (:e s03-direct-sampler-phase-written-equations)
                                       (:e svexlist-vars) member-equal (:e equal) (:e consp) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-local-sampler-clock-completes-the-draw-and-initializes-multiplication
  (let ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))
        (lo (nth 13 saved)) (sum (nth 15 saved)))
    (implies (and (equal (len saved) 18) (equal (car saved) 6)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 sum))
      (equal (s03-select-sampler-field-expressions '("phase" "draw_bits" "bit_index" "target_work")
                                                  *s03-sampler-storage-names* next)
             (list 7 0 (acl2::ts-u64 (+ (acl2::ts-rotl sum 17) lo)) 0))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates
                 s03-local-draw-rotate-environment-agrees-on-the-sum-and-low-word
                 (:instance s03-local-draw-rotate-outputs-use-the-saved-sum-and-low-word (lo (nth 13 saved)) (sum (nth 15 saved)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-draw-rotate-outputs*)
                            (env1 (s03-live-local-clock-environment saved seed index score rom))
                            (env2 (list (s14-old-pin "state_lo" (nth 13 saved)) (s14-old-pin "sum_words" (nth 15 saved))))))
           :in-theory (union-theories '((:e s03-live-sampler-written-fields) (:e s03-direct-sampler-phase-written-equations)
                                       (:e svexlist-vars) member-equal (:e equal) (:e consp) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
