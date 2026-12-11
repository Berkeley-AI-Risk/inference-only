(in-package "SV")
(include-book "source-sampler-cross-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-live-cdf-clock-has-defined-winner-and-done-at-the-source-probes
  (b* ((pre (mv-nth 1 (s03-source-edge env)))
       (inputs (s03-cdf-from-observed-registers pre))
       (prefix (svex-env-lookup (make-svar :name "prefix" :delay 1) inputs))
       (mass (svex-env-lookup (make-svar :name "row_data" :delay 1) inputs))
       (target (svex-env-lookup (make-svar :name "target_work" :delay 1) inputs))
       (row (svex-env-lookup (make-svar :name "row" :delay 1) inputs))
       (selected (svex-env-lookup (make-svar :name "selected" :delay 1) inputs)))
    (implies (and (s03-cdf-live-edge-p inputs) (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass)
                  (unsigned-byte-p 40 target) (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected))
      (equal (s03-measured-paths '("winner" "done") pre)
             (list (if (acl2::ts-cdf-cross-p prefix mass target) row selected)
                   (if (equal row 511) 1 0)))))
  :hints (("Goal"
           :use stories260k-fit03-physical-sampler-crossing-updates-the-cdf-and-exposes-the-winner
           :in-theory (union-theories '(s03-measured-paths binary-append cons-equal car-cons cdr-cons
                                        (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-measured-winner-and-done-vector-is-the-two-output-pins
  (equal (s03-measured-paths '("winner" "done") pre)
         (list (s260-pin "winner" pre) (s260-pin "done" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin) (svex-env-lookup))))))

(local (defthmd s03-the-cdf-inputs-and-output-vector-agree-in-both-source-observations
  (let ((expanded (mv-nth 1 (s03-work-edge env)))
        (source (mv-nth 1 (s03-source-edge env))))
    (and (equal (s03-cdf-from-observed-registers expanded)
                (s03-cdf-from-observed-registers source))
         (equal (s03-measured-paths '("winner" "done") expanded)
                (s03-measured-paths '("winner" "done") source))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-cross-pre-paths*))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("winner" "done"))))
           :in-theory (union-theories '(s03-cdf-from-observed-registers (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (inputs (s03-cdf-from-observed-registers pre))
       (prefix (svex-env-lookup (make-svar :name "prefix" :delay 1) inputs))
       (mass (svex-env-lookup (make-svar :name "row_data" :delay 1) inputs))
       (target (svex-env-lookup (make-svar :name "target_work" :delay 1) inputs))
       (row (svex-env-lookup (make-svar :name "row" :delay 1) inputs))
       (selected (svex-env-lookup (make-svar :name "selected" :delay 1) inputs)))
    (implies (and (s03-cdf-live-edge-p inputs) (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass)
                  (unsigned-byte-p 40 target) (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected))
      (and (equal (s260-pin "winner" pre)
                  (if (acl2::ts-cdf-cross-p prefix mass target) row selected))
           (equal (s260-pin "done" pre) (if (equal row 511) 1 0)))))
  :hints (("Goal"
           :use (s03-live-cdf-clock-has-defined-winner-and-done-at-the-source-probes
                 s03-the-cdf-inputs-and-output-vector-agree-in-both-source-observations)
           :in-theory (union-theories '(s03-measured-winner-and-done-vector-is-the-two-output-pins cons-equal)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-cdf-phase-effects-after-the-crossing-record-the-terminal-sampled-token-and-generator
  (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                (equal (s03-sampler-effect-word "phase" 4 nil pre) 9)
                (bitp (s260-pin "done" pre))
                (implies (equal (s260-pin "done" pre) 1)
                  (unsigned-byte-p 9 (s260-pin "winner" pre))))
    (equal (cdr (s03-observed-sampler-phase-effects pre post owner))
           (if (equal (s260-pin "done" pre) 1)
             (list (list :sample-commit owner (s03-sampler-effect-rng pre)
                         (s260-pin "winner" pre) (s03-sampler-effect-rng post)))
             nil)))
  :hints (("Goal"
           :use ((:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 9) (raw (s260-pin "winner" pre))))
           :in-theory (union-theories '(s03-observed-sampler-phase-effects bitp cdr-cons binary-append
                                        (:e equal) (:e posp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
