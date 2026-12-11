(in-package "SV")
(include-book "source-sampler-live-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-cross-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-local-cdf-written-equations* (s03-direct-sampler-phase-written-equations 9))
(defconst *s03-local-cdf-outputs* (take 4 *s03-local-cdf-written-equations*))

(local (fgl::def-fgl-thm s03-local-cdf-outputs-update-the-running-interval
  (implies (and (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target)
                (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected))
    (let ((choice (if (acl2::ts-cdf-cross-p prefix mass target) row selected)))
      (equal (svexlist-eval *s03-local-cdf-outputs* (s03-cdf-data-environment prefix mass target row selected))
             (list (if (equal row 511) 0 8) (loghead 9 (1+ row)) choice (+ prefix mass)))))
  :rule-classes nil))

(defund s03-local-cdf-inputs (saved)
  (s03-cdf-data-environment (nth 8 saved) (nth 5 saved) (nth 9 saved) (nth 1 saved) (nth 2 saved)))

(local (defthmd s03-local-cdf-reads-the-saved-mass-and-accumulators
  (svex-envs-agree (svexlist-vars *s03-local-cdf-outputs*)
    (s03-live-local-clock-environment saved seed index score rom) (s03-local-cdf-inputs saved))
  :hints (("Goal"
           :in-theory (enable s03-local-cdf-inputs s03-cdf-data-environment s03-live-local-clock-environment
                              s03-local-sampler-clock-environment svex-envs-agree svex-env-lookup svex-env-fix
                              s14-old-pin nth)))))

(local (defthmd s03-local-cdf-word-positions
  (and (equal (nth 1 saved) (cadr saved))
       (equal (nth 2 saved) (caddr saved))
       (equal (nth 5 saved) (cadr (cddddr saved)))
       (equal (nth 8 saved) (car (cddddr (cddddr saved))))
       (equal (nth 9 saved) (cadr (cddddr (cddddr saved)))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-local-crossing-observes-the-four-numeric-next-words
  (implies (and (equal (len saved) 18) (equal (car saved) 9))
    (let ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)))
      (equal (list (car next) (nth 1 next) (nth 2 next) (nth 8 next))
             (svexlist-eval *s03-local-cdf-outputs* (s03-live-local-clock-environment saved seed index score rom)))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates)
           :in-theory (union-theories '((:e s03-live-sampler-written-fields) (:e s03-direct-sampler-phase-written-equations)
                                       s03-select-sampler-field-expressions member-equal s03-local-cdf-word-positions
                                       svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons cons-equal
                                       (:e equal) (:e not) (:e consp))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-local-cdf-clock-updates-the-saved-prefix-interval-and-selection
  (let* ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))
         (prefix (nth 8 saved)) (mass (nth 5 saved)) (target (nth 9 saved))
         (row (nth 1 saved)) (selected (nth 2 saved))
         (choice (if (acl2::ts-cdf-cross-p prefix mass target) row selected)))
    (implies (and (equal (len saved) 18) (equal (car saved) 9)
                  (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected))
      (equal (list (car next) (nth 1 next) (nth 2 next) (nth 8 next))
             (list (if (equal row 511) 0 8) (loghead 9 (1+ row)) choice (+ prefix mass)))))
  :hints (("Goal"
           :use (s03-local-crossing-observes-the-four-numeric-next-words
                 s03-local-cdf-reads-the-saved-mass-and-accumulators
                 (:instance s03-local-cdf-outputs-update-the-running-interval
                            (prefix (nth 8 saved)) (mass (nth 5 saved)) (target (nth 9 saved))
                            (row (nth 1 saved)) (selected (nth 2 saved)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-cdf-outputs*)
                            (env1 (s03-live-local-clock-environment saved seed index score rom))
                            (env2 (s03-local-cdf-inputs saved))))
           :in-theory (union-theories '(s03-local-cdf-inputs (:e svexlist-vars)) (theory 'minimal-theory))))
  :rule-classes nil)
