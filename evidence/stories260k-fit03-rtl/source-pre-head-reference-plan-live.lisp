(in-package "SV")
(include-book "source-pre-head-reference-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-a-greedy-plan-always-includes-the-eight-head-blocks
  (<= 8 (len (acl2::tp-plan pos count)))
  :hints (("Goal" :induct (acl2::tp-plan pos count)
           :in-theory (e/d (acl2::tp-plan acl2::tp-head acl2::tp-rms acl2::tp-block)
                           (acl2::tp-position acl2::tp-layers))))
  :rule-classes :linear))

(local (defthm s03-the-compute-region-suffix-keeps-all-eight-head-blocks
  (<= 8 (len (acl2::m5d-after-position pos limit)))
  :hints (("Goal" :in-theory (e/d (acl2::m5d-after-position acl2::tp-head acl2::tp-rms acl2::tp-block)
                                 (acl2::tp-plan))))
  :rule-classes :linear))

(local (defthmd s03-the-remaining-final-normalization-segment-has-more-than-the-two-greedy-blocks
  (implies (and (natp pc) (<= 90 pc) (< pc 98))
    (< 2 (len (acl2::m5d-remaining-plan pc ell pos limit))))
  :hints (("Goal"
           :cases ((equal pc 90) (equal pc 91) (equal pc 92) (equal pc 93)
                   (equal pc 94) (equal pc 95) (equal pc 96) (equal pc 97))
           :in-theory (e/d (acl2::m5d-remaining-plan acl2::m5d-after-region acl2::m5d-region-blocks
                            acl2::m5d-source-region acl2::m5d-local-blocks acl2::m5d-layout
                            acl2::tp-head acl2::tp-rms acl2::tp-block nth nthcdr)
                           (acl2::tp-position acl2::tp-layer acl2::tp-layers acl2::tp-plan))
           :do-not-induct t))))

(local (defthmd s03-every-pre-head-reference-cursor-has-more-than-the-greedy-reduction-tail
  (implies (and (natp pc) (< pc 98))
    (< 2 (len (acl2::m5d-remaining-plan pc ell pos limit))))
  :hints (("Goal" :cases ((< pc 2) (< pc 90))
           :use s03-the-remaining-final-normalization-segment-has-more-than-the-two-greedy-blocks
           :in-theory (e/d (acl2::m5d-remaining-plan acl2::m5d-after-region)
                           (acl2::m5d-local-blocks acl2::m5d-region-blocks acl2::m5d-after-position
                            acl2::tp-layers acl2::tp-plan))
           :do-not-induct t))))

(local (defthmd s03-the-cursor-projections-agree-on-the-remaining-greedy-plan
  (implies (equal (acl2::m5d-logical-cursor cursor) (acl2::m5d-reference-cursor greedy))
    (equal (car (acl2::m5d-logical-cursor cursor)) (acl2::tp-get :plan greedy)))
  :hints (("Goal" :in-theory (enable acl2::m5d-reference-cursor)))))

(local (defthmd s03-the-running-cursor-projects-its-remaining-plan-and-bounded-pc
  (implies (and (s14-progress-domain cursor) (true-listp cursor) (equal (len cursor) 10))
    (and (natp (nth 2 cursor))
         (equal (car (acl2::m5d-logical-cursor cursor))
                (acl2::m5d-remaining-plan (nth 2 cursor) (nth 7 cursor) (nth 8 cursor) (nth 9 cursor)))))
  :hints (("Goal"
           :use s03-a-progress-cursor-has-the-canonical-word-widths
           :in-theory (union-theories '(acl2::m5d-logical-cursor nth car-cons cdr-cons (:e zp) (:e binary-+)
                                        unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-an-aligned-pre-head-source-cursor-has-an-active-sampled-reference-transaction
  (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                (< (nth 2 (s03-pre-head-saved-cursor prior)) 98) (equal (len tail) 2))
    (consp (acl2::tp-get :plan sampled)))
  :hints (("Goal"
           :use (s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 (:instance s03-the-running-cursor-projects-its-remaining-plan-and-bounded-pc
                            (cursor (s03-pre-head-saved-cursor prior)))
                 (:instance s03-the-cursor-projections-agree-on-the-remaining-greedy-plan
                            (cursor (s03-pre-head-saved-cursor prior)))
                 (:instance s03-every-pre-head-reference-cursor-has-more-than-the-greedy-reduction-tail
                            (pc (nth 2 (s03-pre-head-saved-cursor prior))) (ell (nth 7 (s03-pre-head-saved-cursor prior)))
                            (pos (nth 8 (s03-pre-head-saved-cursor prior))) (limit (nth 9 (s03-pre-head-saved-cursor prior)))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p acl2::s03-sampled-core-fresh-shadow-p
                                        acl2::s03-reference-core-matches-p binary-append (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
