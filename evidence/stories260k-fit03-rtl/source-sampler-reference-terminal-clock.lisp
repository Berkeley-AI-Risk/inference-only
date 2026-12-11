(in-package "SV")
(include-book "source-sampler-reference-terminal-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-cross-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-cdf-generator-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-cdf-physical-fields-match-reference-p (pre sampled)
  (b* ((row (acl2::tp-get :row sampled))
       (prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (selected (acl2::tp-get :selected sampled)))
    (and (equal (acl2::tp-get :phase sampled) :cross)
         (equal (s260-pin '("sampler" . "row") pre) row)
         (equal (s260-pin '("sampler" . "prefix") pre) prefix)
         (equal (s260-pin '("sampler" . "row_data") pre) mass)
         (equal (s260-pin '("sampler" . "target_work") pre) target)
         (equal (s260-pin '("sampler" . "selected") pre) selected)
         (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected)
         (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target))))

(local (defthmd s03-terminal-generator-command-vector-has-the-live-controls-and-last-row
  (implies (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                  (list 1 0 0 payload 9 511 seed-lo seed-hi lo hi))
    (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
         (equal (s260-pin '("sampler" . "phase") pre) 9)
         (equal (s260-pin '("sampler" . "row") pre) 511)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin cons-equal) (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-defined-terminal-cdf-observation-exposes-the-reference-winner-and-crossing
  (b* (((mv & pre post) (s03-work-edge env))
       (prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (selected (acl2::tp-get :selected sampled))
       (crosses (acl2::ts-cdf-cross-p prefix mass target)))
    (implies (and (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9)
                  (equal (s260-pin '("sampler" . "row") pre) 511))
      (and (equal (s260-pin "done" pre) 1)
           (equal (s260-pin "winner" pre) (if crosses 511 selected))
           (equal (s03-sampler-effect-word "phase" 4 nil pre) 9)
           (equal (car (s03-observed-sampler-phase-effects pre post (acl2::tp-get :owner sampled)))
                  (list :cdf-cross (acl2::tp-get :owner sampled) 511 prefix mass target
                        (+ prefix mass) crosses)))))
  :hints (("Goal"
           :use (s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token
                 (:instance s03-the-live-source-cdf-crossing-record-reports-the-exact-physical-interval
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 4) (raw 9)))
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p
                                        s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts
                                        s03-sampler-effect-word (:e equal) (:e posp) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-live-source-terminal-clock-emits-the-reference-sampling-and-tape-effects
  (b* (((mv & pre post) (s03-work-edge env))
       (owner (acl2::tp-get :owner sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (sampling (s03-observed-sampler-phase-effects pre post owner)))
    (implies (and (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin "length" pre) length) (unsigned-byte-p 8 length)
                  (equal (acl2::tp-get :rng sampled) (list lo hi))
                  (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower)
                  (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 0 0 (4vec upper lower) 9 511 seed-lo seed-hi lo hi)))
      (equal (append sampling (s260-effect-rows :write owner (s260-tape-row t pre post)))
             (mv-nth 1 (acl2::ts-sample-clock rom sampled)))))
  :hints (("Goal"
           :use (s03-terminal-cdf-observer-reports-the-saved-generator-and-its-exact-advance
                 s03-defined-terminal-cdf-observation-exposes-the-reference-winner-and-crossing
                 s03-terminal-physical-sampler-and-tape-effects-match-the-reference-commit
                 (:instance s03-terminal-generator-command-vector-has-the-live-controls-and-last-row
                            (pre (mv-nth 1 (s03-work-edge env))) (payload (4vec upper lower))))
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p
                                        unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
