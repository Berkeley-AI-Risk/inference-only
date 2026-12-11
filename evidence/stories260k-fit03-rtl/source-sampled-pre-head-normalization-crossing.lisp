(in-package "SV")
(include-book "source-sampled-pre-head-retirement-coordinates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-logical-block-start-is-at-or-before-its-current-pc
  (implies (acl2::m5d-hardware-coordinate-p pc ell pos limit)
    (and (natp (acl2::m5d-first-pc pc)) (<= (acl2::m5d-first-pc pc) pc)))
  :hints (("Goal"
           :use ((:instance acl2::m5d-source-row-identifies-current-and-following-blocks
                            (acl2::pc pc) (acl2::ell ell) (acl2::pos pos)))
           :in-theory (e/d (acl2::m5d-hardware-coordinate-p acl2::m5d-row-law acl2::m5d-first-pc)
                           (acl2::m5d-layout acl2::m5d-source-region acl2::tp-layer acl2::tp-head))
           :do-not-induct t))))

(local (defthmd s03-the-logical-program-before-normalization-can-advance-at-most-one-pc
  (implies (and (acl2::m5d-hardware-coordinate-p pc ell pos limit) (< pc 90))
    (<= (caddr (acl2::m5d-pc-target pc age i j k ell pos limit)) (1+ pc)))
  :hints (("Goal"
           :use s03-the-logical-block-start-is-at-or-before-its-current-pc
           :in-theory (union-theories '(acl2::m5d-pc-target acl2::m5d-next-block-site
                                        acl2::m5d-hardware-coordinate-p nth car-cons cdr-cons
                                        (:e equal) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-natural-instruction-index-below-normalization-is-at-least-one-clock-before-it
  (implies (and (natp pc) (< pc 90)) (<= (1+ pc) 90))))

(local (defthmd s03-the-quiet-cursor-row-before-normalization-reaches-at-most-its-entry
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       ((list controls successor) (s14-progress-row cursor 91)))
    (implies (and (s14-progress-domain cursor) (< pc 90)
                  (equal (nth 5 controls) 0) (equal (nth 6 controls) 0))
      (<= (caddr successor) 90)))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 (:instance m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline (status 91))
                 s03-the-logical-program-before-normalization-can-advance-at-most-one-pc
                 s03-a-natural-instruction-index-below-normalization-is-at-least-one-clock-before-it)
           :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
                                        car-cons cdr-cons (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-a-quiet-pre-head-clock-cannot-skip-the-final-normalization-entry
  (b* ((common (s260-source-configuration))
       (cursor (list 1 0 pc age i j k ell pos limit))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 90)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (<= (caddr (s03-pre-head-saved-cursor next)) 90)))
  :hints (("Goal"
           :use (s03-the-quiet-cursor-row-before-normalization-reaches-at-most-its-entry
                 (:instance stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
