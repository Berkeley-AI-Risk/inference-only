(in-package "SV")
(include-book "source-sampler-reference-sum-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-register-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-sampler-row-bank-is-the-fifth-saved-word
  (equal (nth 4 saved) (car (cddddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-nonstore-retained-field-list-projects-the-original-rows
  (implies (member-equal phase '(1 2 3 5 6 7 8 9))
    (equal (nth (if (member-equal phase '(7 9)) 1 3)
                (s03-select-sampler-field-expressions (s03-sampler-phase-retained-fields phase)
                                                     *s03-sampler-storage-names* words))
           (nth 4 words)))
  :hints (("Goal"
           :cases ((equal phase 1) (equal phase 2) (equal phase 3) (equal phase 5)
                   (equal phase 6) (equal phase 7) (equal phase 8) (equal phase 9))
           :in-theory (union-theories '(s03-select-sampler-field-expressions
                                        s03-sampler-row-bank-is-the-fifth-saved-word
                                        (:e s03-sampler-phase-retained-fields) member-equal nth
                                        car-cons cdr-cons (:e endp) (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-all-released-non-store-sampler-phases-keep-the-packed-row-word
  (implies (and (s03-typed-sampler-registers-p saved)
                (member-equal (car saved) '(1 2 3 5 6 7 8 9)))
    (equal (nth 4 (s03-live-sampler-edge saved)) (nth 4 saved)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-live-sampler-clock-keeps-the-saved-values-of-unwritten-registers
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-the-nonstore-retained-field-list-projects-the-original-rows
                            (phase (car saved)) (words saved))
                 (:instance s03-the-nonstore-retained-field-list-projects-the-original-rows
                            (phase (car saved)) (words (s03-live-sampler-edge saved))))
           :in-theory (union-theories '(s03-live-sampler-edge s03-typed-sampler-registers-p
                                        member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-reference-row-list-is-unchanged-by-writing-an-unrelated-field
  (equal (acl2::tp-get key (acl2::tp-set field value sampled))
         (if (equal key field) value (acl2::tp-get key sampled)))
  :hints (("Goal" :induct (put-assoc-equal field value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(local (defthmd s03-non-sum-reference-sampler-clocks-retain-the-reference-rows
  (implies (not (equal (acl2::tp-get :phase sampled) :sum))
    (equal (acl2::tp-get :rows (mv-nth 0 (acl2::ts-sample-clock rom sampled)))
           (acl2::tp-get :rows sampled)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update acl2::tp-reply
                                        s03-reference-row-list-is-unchanged-by-writing-an-unrelated-field
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-equal-reference-rows-give-the-same-packed-row-invariant
  (implies (and (equal (acl2::tp-get :rows after) (acl2::tp-get :rows before))
                (s03-packed-sampler-rows-match-reference-p packed before))
    (s03-packed-sampler-rows-match-reference-p packed after))
  :hints (("Goal"
           :use ((:instance s03-packed-sampler-rows-match-reference-p-necc
                            (sampled before) (probe (s03-packed-sampler-rows-match-reference-p-witness packed after))))
           :expand ((s03-packed-sampler-rows-match-reference-p packed after))
           :in-theory (union-theories '(acl2::ts-row) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-related-packed-score-and-mass-bank-stays-related-through-each-local-sampler-clock
  (b* ((phase (car saved))
       (row (acl2::tp-get :row sampled))
       (mass (acl2::tp-get :mass sampled))
       (total (acl2::tp-get :total sampled))
       (packed (nth 4 saved))
       (after (s03-live-sampler-edge saved))
       (reference (mv-nth 0 (acl2::ts-sample-clock rom sampled))))
    (implies (and (s03-typed-sampler-registers-p saved)
                  (member-equal phase '(1 2 3 4 5 6 7 8 9))
                  (equal (equal phase 4) (equal (acl2::tp-get :phase sampled) :sum))
                  (s03-packed-sampler-rows-match-reference-p packed sampled)
                  (implies (equal phase 4)
                    (and (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total)
                         (equal (nth 1 saved) row) (equal (nth 10 saved) mass) (equal (nth 7 saved) total))))
      (s03-packed-sampler-rows-match-reference-p (nth 4 after) reference)))
  :hints (("Goal"
           :use (s03-all-released-non-store-sampler-phases-keep-the-packed-row-word
                 s03-non-sum-reference-sampler-clocks-retain-the-reference-rows
                 (:instance s03-sampler-mass-and-total-advance-together-on-the-local-sum-clock
                            (seed 0) (index 0) (payload 0) (rom acl2::*s03-packed-sampling-image*))
                 s03-reference-sum-clock-stores-the-addressed-mass-and-adds-it-to-the-total
                 (:instance stories260k-fit03-writing-one-exact-mass-preserves-agreement-of-all-512-physical-and-reference-rows
                            (packed (nth 4 saved)) (index (acl2::tp-get :row sampled)) (mass (acl2::tp-get :mass sampled)))
                 (:instance s03-equal-reference-rows-give-the-same-packed-row-invariant
                            (after (mv-nth 0 (acl2::ts-sample-clock rom sampled))) (before sampled)
                            (packed (nth 4 saved)))
                 (:instance s03-equal-reference-rows-give-the-same-packed-row-invariant
                            (after (mv-nth 0 (acl2::ts-sample-clock rom sampled)))
                            (before (acl2::ts-write-row (acl2::tp-get :row sampled) (acl2::tp-get :mass sampled) sampled))
                            (packed (s03-physical-mass-store (acl2::tp-get :row sampled) (acl2::tp-get :mass sampled) (nth 4 saved)))))
           :in-theory (union-theories '(s03-typed-sampler-registers-p s03-live-sampler-edge
                                        member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
