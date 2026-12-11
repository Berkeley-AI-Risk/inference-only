(in-package "SV")
(include-book "source-pre-head-reference-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-final-normalization-lane-count (cursor)
  (let ((pc (nth 2 cursor)))
    (cond ((< pc 94) 0)
          ((< pc 98) (nth 4 cursor))
          (t 64))))

(local (defthmd s03-the-reference-normalization-site-has-the-expected-lane-and-clock-bounds
  (implies (and (natp pc) (<= 90 pc) (< pc 98))
    (and (equal (acl2::m5d-pc-slot pc 0 pos) (if (member-equal pc '(93 96)) 128 8))
         (equal (acl2::m5d-pc-dim pc 0 pos 0) (if (member-equal pc '(90 92 93)) 1 64))
         (equal (acl2::m5d-pc-dim pc 0 pos 1) 1)
         (equal (acl2::m5d-pc-dim pc 0 pos 2) 1)))
  :hints (("Goal"
           :cases ((equal pc 90) (equal pc 91) (equal pc 92) (equal pc 93)
                   (equal pc 94) (equal pc 95) (equal pc 96) (equal pc 97))
           :in-theory (enable acl2::m5d-pc-slot acl2::m5d-pc-dim acl2::m5d-source-block
                              acl2::m5d-local-blocks acl2::m5d-region-blocks acl2::m5d-source-region
                              acl2::m5d-layout acl2::m5d-within-block acl2::tp-slot acl2::tp-head
                              acl2::tp-rms acl2::tp-block nth nthcdr)
           :do-not-induct t))))

(local (defthmd s03-the-reference-normalization-clock-counts-one-lane-only-at-saturation-retirement
  (let* ((target (acl2::m5d-pc-target pc age lane 0 0 0 pos pos))
         (new-pc (nth 2 target))
         (prior (list 1 0 pc age lane 0 0 0 pos pos)))
    (implies (and (<= 90 pc) (< pc 98) (acl2::m5d-live-coordinate-p pc age lane 0 0 0 pos pos))
      (and (<= 90 new-pc) (<= new-pc 98)
           (equal (s03-final-normalization-lane-count target)
                  (+ (s03-final-normalization-lane-count prior)
                     (if (and (equal pc 97) (equal age 7)) 1 0))))))
  :hints (("Goal"
           :cases ((equal pc 90) (equal pc 91) (equal pc 92) (equal pc 93)
                   (equal pc 94) (equal pc 95) (equal pc 96) (equal pc 97))
           :use s03-the-reference-normalization-site-has-the-expected-lane-and-clock-bounds
           :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
                            acl2::m5d-pc-target acl2::m5d-pc-class acl2::m5d-next-block-site
                            acl2::m5d-within-block acl2::m5d-first-pc acl2::m5d-body-width
                            (:e acl2::m5d-layout) s03-final-normalization-lane-count)
                           (acl2::m5d-pc-slot acl2::m5d-pc-dim acl2::m5d-layout))
           :do-not-induct t))))

(defthm stories260k-fit03-the-final-normalization-schedule-counts-a-lane-at-each-physical-saturation-retirement
  (let* ((prior (list 1 0 pc age lane 0 0 0 pos pos))
         (row (s14-progress-row prior 91)) (next (cadr row)))
    (implies (and (<= 90 pc) (< pc 98) (s14-progress-domain prior)
                  (equal (nth 5 (car row)) 0) (equal (nth 6 (car row)) 0))
      (and (<= 90 (nth 2 next)) (<= (nth 2 next) 98)
           (equal (s03-final-normalization-lane-count next)
                  (+ (s03-final-normalization-lane-count prior)
                     (if (and (equal pc 97) (equal age 7)) 1 0))))))
  :hints (("Goal"
           :use ((:instance m5d-running-hardware-has-the-source-coordinate (i lane) (j 0) (k 0) (ell 0) (limit pos))
                 (:instance m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline
                            (i lane) (j 0) (k 0) (ell 0) (limit pos) (status 91))
                 s03-the-reference-normalization-clock-counts-one-lane-only-at-saturation-retirement)
           :in-theory (union-theories '((:e unsigned-byte-p) (:e binary-+)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
