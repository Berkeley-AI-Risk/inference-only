(in-package "SV")
(include-book "source-sampler-live-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-local-gap-outputs* (s03-direct-sampler-phase-written-equations 2))

(defun s03-local-gap-data (saved)
  (list (s14-old-pin "maximum" (nth 3 saved)) (s14-old-pin "row_data" (nth 5 saved))))

(local (fgl::def-fgl-thm s03-local-gap-evaluates-the-known-signed-score-difference
  (implies (and (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 score))
    (equal (svexlist-eval *s03-local-gap-outputs*
                         (list (s14-old-pin "maximum" maximum) (s14-old-pin "row_data" score)))
           (list 3 (loghead 40 (- (logext 40 maximum) (logext 40 score))))))
  :rule-classes nil))

(local (defthmd s03-local-gap-uses-only-the-maximum-and-row-data
  (svex-envs-agree (svexlist-vars *s03-local-gap-outputs*)
    (s03-live-local-clock-environment saved seed index score rom) (s03-local-gap-data saved))
  :hints (("Goal"
           :in-theory (enable s03-local-gap-data s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin nth)))))

(defthm stories260k-fit03-local-sampler-clock-computes-the-signed-score-gap
  (let ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))
        (maximum (nth 3 saved)) (word (nth 5 saved)))
    (implies (and (equal (len saved) 18) (equal (car saved) 2)
                  (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 word))
      (equal (s03-select-sampler-field-expressions '("phase" "difference") *s03-sampler-storage-names* next)
             (list 3 (loghead 40 (- (logext 40 maximum) (logext 40 word)))))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates
                 s03-local-gap-uses-only-the-maximum-and-row-data
                 (:instance s03-local-gap-evaluates-the-known-signed-score-difference
                            (maximum (nth 3 saved)) (score (nth 5 saved)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-gap-outputs*)
                            (env1 (s03-live-local-clock-environment saved seed index score rom))
                            (env2 (s03-local-gap-data saved))))
           :in-theory (union-theories '(s03-local-gap-data (:e s03-live-sampler-written-fields)
                                       (:e s03-direct-sampler-phase-written-equations) (:e svexlist-vars)
                                       member-equal (:e equal) (:e consp) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-local-lookup-outputs* (s03-direct-sampler-phase-written-equations 3))

(defun s03-local-lookup-data (saved rom)
  (list (cons "exp_rom" rom) (s14-old-pin "difference" (nth 6 saved))))

(local (fgl::def-fgl-thm s03-local-lookup-uses-the-fixed-table-and-cutoff
  (implies (unsigned-byte-p 40 difference)
    (let ((address (ash difference -8)))
      (equal (svexlist-eval *s03-local-lookup-outputs*
                           (list (cons "exp_rom" acl2::*s03-packed-sampling-image*)
                                 (s14-old-pin "difference" difference)))
             (list 4 (if (< address 4096) (s03-sampler-packed-mass address) 0)))))
  :rule-classes nil))

(local (defthmd s03-local-mass-lookup-uses-only-the-gap-and-table
  (svex-envs-agree (svexlist-vars *s03-local-lookup-outputs*)
    (s03-live-local-clock-environment saved seed index score rom) (s03-local-lookup-data saved rom))
  :hints (("Goal"
           :in-theory (enable s03-local-lookup-data s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin nth)))))

(local (fgl::def-fgl-thm s03-in-range-gap-address-fits-the-table-index
  (implies (and (unsigned-byte-p 40 difference) (< (ash difference -8) 4096))
           (unsigned-byte-p 12 (ash difference -8)))
  :rule-classes nil))

(local (defthmd s03-each-in-range-gap-lookup-returns-the-reference-table-entry
  (let ((address (ash difference -8)))
    (implies (unsigned-byte-p 40 difference)
      (equal (if (< address 4096) (s03-sampler-packed-mass address) 0)
             (if (< address 4096) (nth address acl2::*s03-source-sampling-image*) 0))))
  :hints (("Goal"
           :use (s03-in-range-gap-address-fits-the-table-index
                 (:instance stories260k-fit03-source-packed-sampler-rom-has-the-authenticated-entry
                            (address (ash difference -8))))
           :in-theory (theory 'minimal-theory)))))

(defthm stories260k-fit03-local-sampler-clock-reads-the-reference-mass-table
  (let ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) acl2::*s03-packed-sampling-image*))
        (address (ash (nth 6 saved) -8)))
    (implies (and (equal (len saved) 18) (equal (car saved) 3) (unsigned-byte-p 40 (nth 6 saved)))
      (equal (s03-select-sampler-field-expressions '("phase" "mass") *s03-sampler-storage-names* next)
             (list 4 (if (< address 4096) (nth address acl2::*s03-source-sampling-image*) 0)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates
                            (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-local-mass-lookup-uses-only-the-gap-and-table (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-local-lookup-uses-the-fixed-table-and-cutoff (difference (nth 6 saved)))
                 (:instance s03-each-in-range-gap-lookup-returns-the-reference-table-entry (difference (nth 6 saved)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-lookup-outputs*)
                            (env1 (s03-live-local-clock-environment saved seed index score acl2::*s03-packed-sampling-image*))
                            (env2 (s03-local-lookup-data saved acl2::*s03-packed-sampling-image*))))
           :in-theory (union-theories '(s03-local-lookup-data (:e s03-live-sampler-written-fields)
                                       (:e s03-direct-sampler-phase-written-equations) (:e svexlist-vars)
                                       member-equal (:e equal) (:e consp) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
