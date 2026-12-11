(in-package "ACL2")
(include-book "reference-sampled-core-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-region-prefix/reference-fitted-region-prefix" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-plan tp-position tp-layer tp-head tp-layers tp-decode
                           tp-run-plan tp-run-block tp-transaction tp-get
                           m5d-plan-split m5d-fresh-block-prefix-ram m5d-inflight
                           m5d-reference-cache-shadows-through m5d-layout (tau-system))))

; The ordinal-to-site projection follows the original fitted reference
; argument. Its input comes from the sampled launch and numerical shadow.
(local (defthmd s03-an-appended-schedule-selects-the-fresh-block-and-numerical-prefix
  (implies (and (true-listp prefix) (consp suffix))
    (let* ((full (append prefix suffix))
           (block (nfix (- (len full) (len suffix)))))
      (and (equal (nth block full) (car suffix))
           (equal (m5d-fresh-block-prefix-ram rom tape full block index)
                  (s14-reference-span index 0 (car suffix)
                    (tp-run-plan prefix nil rom tape) rom tape)))))
  :hints (("Goal" :in-theory (enable m5d-fresh-block-prefix-ram) :do-not-induct t))))

(local (defthmd s03-the-fitted-clock-prefix-is-a-proper-plan
  (true-listp (m5d-prior-clock-blocks pc ell pos))
  :hints (("Goal" :in-theory (enable m5d-prior-clock-blocks m5d-previous-regions)
           :do-not-induct t))))

(local (defthmd s03-the-fitted-live-site-selects-the-next-reference-block
  (implies (m5d-hardware-coordinate-p pc ell pos limit)
    (and (consp (m5d-remaining-plan pc ell pos limit))
         (equal (car (m5d-remaining-plan pc ell pos limit)) (m5d-source-block pc ell pos))))
  :hints (("Goal" :use (m5d-source-row-identifies-current-and-following-blocks)
           :in-theory (e/d (m5d-hardware-coordinate-p m5d-row-law m5d-source-block m5d-remaining-plan
                            m5d-region-blocks m5d-local-blocks)
                           (m5d-after-region m5d-prefix-blocks m5d-region-start-p m5d-region-end-p))
           :do-not-induct t))))

(local (defthmd s03-the-fitted-clock-cursor-selects-the-literal-plan-and-index
  (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
    (equal (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit))
           (list (m5d-remaining-plan pc ell pos limit) (m5d-pc-index pc ell pos i j k) age)))
  :hints (("Goal" :in-theory (e/d (m5d-logical-cursor m5d-pc-index m5d-pc-dim
                                  m5d-body-width m5d-within-block)
                                 (m5d-source-block m5d-remaining-plan m5d-flat-index))
           :do-not-induct t))))

(defthm stories260k-fit03-a-cached-sampled-transaction-at-an-aligned-site-uses-the-fresh-fitted-computation-prefix
  (let* ((tape (tp-get :tape sampled))
         (index (m5d-pc-index pc ell pos i j k))
         (block (m5d-source-block pc ell pos)))
    (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                  (consp (tp-get :plan sampled))
                  (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor greedy)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit)))
      (equal (tp-transaction (tp-decode (car (tp-get :plan sampled)) (tp-get :index sampled))
                             (tp-get :ram sampled) rom tape)
             (tp-transaction (tp-decode block index)
                             (m5d-computational-prefix-at-site pc index ell pos rom tape) rom tape))))
  :hints (("Goal"
           :use (stories260k-fit03-the-active-sampled-reference-transaction-uses-its-fresh-canonical-model-prefix
                 m5d-full-original-fresh-schedule-splits-at-the-fitted-clock-block
                 s03-the-fitted-live-site-selects-the-next-reference-block
                 s03-the-fitted-clock-cursor-selects-the-literal-plan-and-index
                 s03-the-fitted-clock-prefix-is-a-proper-plan
                 (:instance s03-an-appended-schedule-selects-the-fresh-block-and-numerical-prefix
                            (tape (tp-get :tape sampled))
                            (prefix (m5d-prior-clock-blocks pc ell pos))
                            (suffix (m5d-remaining-plan pc ell pos limit))
                            (index (m5d-pc-index pc ell pos i j k))))
           :in-theory (e/d (s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p s03-reference-core-data
                            m5d-reference-cursor m5d-canonical-active-block m5d-computational-prefix-at-site m5d-live-coordinate-p)
                           (m5d-pc-index m5d-pc-dim m5d-source-block m5d-remaining-plan m5d-pc-slot
                            m5d-hardware-coordinate-p m5d-prior-clock-blocks s14-reference-span take nthcdr
                            m5d-canonical-prefix-p m5d-cache-shadow-p m5d-engine-valid))
           :do-not-induct t))
  :rule-classes nil)
