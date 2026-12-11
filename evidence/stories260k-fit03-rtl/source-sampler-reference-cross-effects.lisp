(in-package "SV")
(include-book "source-sampler-cdf-contact-values"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-cdf-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-defined-cdf-numbers-decode-the-measured-prefix-mass-and-crossing-test
  (implies (and (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target))
    (and (natp prefix) (natp target) (natp (+ prefix mass))
         (unsigned-byte-p 40 prefix) (unsigned-byte-p 40 mass) (unsigned-byte-p 40 (+ prefix mass))
         (equal (acl2::ts-cdf-cross-p prefix mass target)
                (and (<= prefix target) (< target (+ prefix mass))))))
  :hints (("Goal" :in-theory (enable acl2::ts-cdf-cross-p unsigned-byte-p integer-range-p)))))

(local (defthmd s03-typed-cdf-registers-and-next-prefix-produce-the-crossing-record
  (b* ((row (s260-pin '("sampler" . "row") pre))
       (prefix (s260-pin '("sampler" . "prefix") pre))
       (mass (s260-pin '("sampler" . "row_data") pre))
       (target (s260-pin '("sampler" . "target_work") pre)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9)
                  (equal (s260-pin '("sampler" . "prefix") post) (+ prefix mass))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 39 prefix)
                  (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target))
      (equal (car (s03-observed-sampler-phase-effects pre post owner))
             (list :cdf-cross owner row prefix mass target (+ prefix mass)
                   (acl2::ts-cdf-cross-p prefix mass target)))))
  :hints (("Goal"
           :use ((:instance s03-defined-cdf-numbers-decode-the-measured-prefix-mass-and-crossing-test
                            (prefix (s260-pin '("sampler" . "prefix") pre))
                            (mass (s260-pin '("sampler" . "row_data") pre))
                            (target (s260-pin '("sampler" . "target_work") pre)))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value (width 4) (raw 9))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 9) (raw (s260-pin '("sampler" . "row") pre)))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 40) (raw (s260-pin '("sampler" . "prefix") pre)))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 40) (raw (s260-pin '("sampler" . "row_data") pre)))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 40) (raw (s260-pin '("sampler" . "target_work") pre)))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 40) (raw (s260-pin '("sampler" . "prefix") post))))
           :in-theory (union-theories '(s03-observed-sampler-phase-effects s03-sampler-effect-word
                                        car-cons cdr-cons binary-append
                                        (:e posp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-live-source-cdf-crossing-record-reports-the-exact-physical-interval
  (b* (((mv & pre post) (s03-work-edge env))
       (row (s260-pin '("sampler" . "row") pre))
       (prefix (s260-pin '("sampler" . "prefix") pre))
       (mass (s260-pin '("sampler" . "row_data") pre))
       (target (s260-pin '("sampler" . "target_work") pre))
       (selected (s260-pin '("sampler" . "selected") pre)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "score_write" pre) 0) (equal (s260-pin '("sampler" . "phase") pre) 9)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected) (unsigned-byte-p 39 prefix)
                  (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target))
      (equal (car (s03-observed-sampler-phase-effects pre post owner))
             (list :cdf-cross owner row prefix mass target (+ prefix mass)
                   (acl2::ts-cdf-cross-p prefix mass target)))))
  :hints (("Goal"
           :use (s03-the-live-cdf-clock-updates-the-actual-prefix-and-selected-contacts
                 (:instance s03-typed-cdf-registers-and-next-prefix-produce-the-crossing-record
                            (pre (mv-nth 1 (s03-work-edge env)))
                            (post (mv-nth 2 (s03-work-edge env)))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-reference-cdf-effects-start-with-the-current-row-interval
  (b* ((row (acl2::tp-get :row sampled))
       (prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (selected (acl2::tp-get :selected sampled)))
    (implies (and (equal (acl2::tp-get :phase sampled) :cross)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected)
                  (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target))
      (equal (car (mv-nth 1 (acl2::ts-sample-clock rom sampled)))
             (list :cdf-cross (acl2::tp-get :owner sampled) row prefix mass target (+ prefix mass)
                   (acl2::ts-cdf-cross-p prefix mass target)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-reference-cdf-clock-at-the-last-row-commits-the-token-and-advances-the-generator
                            (acl2::sampled sampled) (acl2::rom rom))
                 (:instance acl2::s03-reference-cdf-clock-before-the-last-row-emits-only-the-crossing
                            (acl2::sampled sampled) (acl2::rom rom)))
           :cases ((equal (acl2::tp-get :row sampled) 511))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
