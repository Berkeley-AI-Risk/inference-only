(in-package "SV")
(include-book "source-sampler-numerical-execution"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-duration"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-local-terminal-cdf-operands-p (saved)
  (and (equal (car saved) 9) (equal (nth 1 saved) 511)
       (unsigned-byte-p 39 (nth 8 saved)) (unsigned-byte-p 31 (nth 5 saved))
       (unsigned-byte-p 40 (nth 9 saved)) (unsigned-byte-p 9 (nth 2 saved))))

(defun s03-preterminal-local-cdf-run (masses saved)
  (cond ((endp masses) saved)
        ((endp (cdr masses)) (s03-live-sampler-edge saved))
        (t (s03-preterminal-local-cdf-run (cdr masses) (s03-live-sampler-two-cdf-edges saved)))))

(local (defthmd s03-ready-final-crossing-has-bounded-operands-before-the-row-load
  (implies (and (s03-local-cdf-pass-ready-p masses saved) (consp masses)
                (equal (nth 1 saved) 511))
    (and (s03-typed-sampler-registers-p saved) (equal (car saved) 8)
         (s03-sampler-packed-rows-fit-p (car (cddddr saved)))
         (unsigned-byte-p 31 (s03-read-physical-sampler-row 511 (car (cddddr saved))))
         (unsigned-byte-p 39 (nth 8 saved)) (unsigned-byte-p 40 (nth 9 saved))
         (unsigned-byte-p 9 (nth 2 saved))))
  :hints (("Goal"
           :expand ((s03-read-unprocessed-scores-p masses 511 (car (cddddr saved)))
                    (acl2::ts-q30-masses-p masses))
           :in-theory (union-theories '(s03-local-cdf-pass-ready-p natp unsigned-byte-p integer-range-p
                                        (:e expt) (:e binary-*) (:e binary-+) (:e <) (:type-prescription len))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-cdf-row-load-preserves-the-other-terminal-operands
  (let ((loaded (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row_data")
                                                (list 9 mass) saved)))
    (and (equal (car loaded) 9)
         (equal (nth 1 loaded) (nth 1 saved)) (equal (nth 2 loaded) (nth 2 saved))
         (equal (nth 5 loaded) mass) (equal (nth 8 loaded) (nth 8 saved))
         (equal (nth 9 loaded) (nth 9 saved))))
  :hints (("Goal" :in-theory (enable s03-sampler-apply-field-updates nth)))))

(local (defthmd s03-reading-the-last-mass-defines-all-terminal-cdf-operands
  (implies (and (s03-local-cdf-pass-ready-p masses saved) (consp masses)
                (equal (nth 1 saved) 511))
    (s03-local-terminal-cdf-operands-p (s03-live-sampler-edge saved)))
  :hints (("Goal"
           :use (s03-ready-final-crossing-has-bounded-operands-before-the-row-load
                 s03-read-mass-edge-replaces-only-phase-and-row-data
                 (:instance s03-evaluating-the-cdf-row-load-preserves-the-other-terminal-operands
                            (mass (s03-read-physical-sampler-row 511 (car (cddddr saved))))))
           :in-theory (union-theories '(s03-local-terminal-cdf-operands-p (:e unsigned-byte-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-ordered-cdf-prefix-prepares-the-defined-terminal-crossing
  (implies (and (s03-local-cdf-pass-ready-p masses saved) (consp masses)
                (equal (+ (nth 1 saved) (len masses)) 512))
    (s03-local-terminal-cdf-operands-p (s03-preterminal-local-cdf-run masses saved)))
  :hints (("Goal" :induct (s03-preterminal-local-cdf-run masses saved)
           :in-theory (disable s03-local-cdf-pass-ready-p s03-live-sampler-two-cdf-edges
                               s03-live-sampler-edge s03-local-terminal-cdf-operands-p))
          ("Subgoal *1/3" :use s03-local-cdf-pass-crosses-a-reference-interval-and-preserves-the-rest)
          ("Subgoal *1/2" :use s03-reading-the-last-mass-defines-all-terminal-cdf-operands
           :in-theory (enable s03-local-cdf-pass-ready-p))))

(local (defthmd s03-preterminal-cdf-run-is-an-odd-number-of-active-clocks
  (equal (s03-preterminal-local-cdf-run masses saved)
         (s03-run-uninterrupted-sampler (nfix (1- (* 2 (len masses)))) saved))
  :hints (("Goal" :induct (s03-preterminal-local-cdf-run masses saved)
           :in-theory (disable s03-live-sampler-edge s03-live-sampler-two-cdf-edges s03-run-uninterrupted-sampler))
          ("Subgoal *1/3"
           :use ((:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks
                            (first 2) (second (1- (* 2 (len (cdr masses)))))))
           :expand ((s03-run-uninterrupted-sampler 2 saved)
                    (s03-run-uninterrupted-sampler 1 (s03-live-sampler-edge saved))
                    (s03-run-uninterrupted-sampler 0 (s03-live-sampler-edge (s03-live-sampler-edge saved))))
           :in-theory (enable s03-live-sampler-two-cdf-edges))
          ("Subgoal *1/2" :expand ((s03-run-uninterrupted-sampler 1 saved)
                                   (s03-run-uninterrupted-sampler 0 (s03-live-sampler-edge saved))))
          ("Subgoal *1/1" :expand ((s03-run-uninterrupted-sampler 0 saved))))))

(defthm stories260k-fit03-full-numerical-sampler-prepares-the-typed-terminal-crossing-after-3137-clocks
  (implies (s03-local-sampling-entry-p scores saved)
    (s03-local-terminal-cdf-operands-p (s03-run-uninterrupted-sampler 3137 saved)))
  :hints (("Goal"
           :use (s03-local-product-boundary-is-initialized-for-the-reference-cdf-scan
                 s03-the-ordered-mass-pass-takes-four-source-clocks-per-row
                 (:instance s03-the-ordered-draw-takes-two-source-clocks
                            (saved (s03-local-sampling-after-masses scores saved)))
                 (:instance s03-the-product-pass-runs-the-same-uninterrupted-source-clock
                            (count 64) (saved (s03-local-sampling-after-draw scores saved)))
                 (:instance s03-the-ordered-cdf-prefix-prepares-the-defined-terminal-crossing
                            (masses (s03-reference-sampling-masses scores))
                            (saved (s03-local-sampling-after-product scores saved)))
                 (:instance s03-preterminal-cdf-run-is-an-odd-number-of-active-clocks
                            (masses (s03-reference-sampling-masses scores))
                            (saved (s03-local-sampling-after-product scores saved)))
                 (:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks (first 2048) (second 2))
                 (:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks (first 2050) (second 64))
                 (:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks (first 2114) (second 1023)))
           :in-theory (union-theories '(s03-local-sampling-entry-p s03-local-sampling-after-masses
                                       s03-local-sampling-after-draw s03-local-sampling-after-product
                                       (:e natp) (:e binary-+) (:e binary-*) (:e unary--) (:e nfix)
                                       (:type-prescription len) acl2::len-when-atom)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
