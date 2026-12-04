(in-package "ACL2")
(include-book "reference-fitted-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cursor-engine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-plan tp-position tp-layer tp-head tp-layers tp-decode
                           tp-run-plan tp-run-block tp-transaction tp-get
                           m5d-plan-split m5d-fresh-block-prefix-ram m5d-inflight
                           m5d-reference-cache-shadows-through m5d-layout (tau-system))))

(defund m5d-computational-prefix-at-site (pc index ell pos rom tape)
   (s14-reference-span index 0 (m5d-source-block pc ell pos)
      (tp-run-plan (m5d-prior-clock-blocks pc ell pos) nil rom tape) rom tape))

(local
 (defthmd m5d-explicit-prefix-of-an-appended-block-schedule
  (implies (and (true-listp prefix) (consp suffix))
    (let* ((p (append prefix suffix))
           (i (nfix (- (len p) (len suffix)))))
      (and (equal (nth i p) (car suffix))
           (equal (m5d-fresh-block-prefix-ram rom tape p i index)
                  (s14-reference-span index 0 (car suffix)
                      (tp-run-plan prefix nil rom tape) rom tape)))))
  :hints (("Goal" :in-theory (enable m5d-fresh-block-prefix-ram)
            :do-not-induct t))))

(local
 (defthmd m5d-fitted-prior-blocks-form-a-proper-list
    (true-listp (m5d-prior-clock-blocks pc ell pos))
   :hints (("Goal" :in-theory (enable m5d-prior-clock-blocks m5d-previous-regions)
       :do-not-induct t))))

(local
 (defthmd m5d-real-source-block-is-the-head-of-the-remaining-plan
  (implies (m5d-hardware-coordinate-p pc ell pos limit)
    (and (consp (m5d-remaining-plan pc ell pos limit))
         (equal (car (m5d-remaining-plan pc ell pos limit))
                (m5d-source-block pc ell pos))))
  :hints (("Goal" :use (m5d-source-row-identifies-current-and-following-blocks)
    :in-theory (e/d (m5d-hardware-coordinate-p m5d-row-law
              m5d-source-block m5d-remaining-plan m5d-region-blocks m5d-local-blocks)
               (m5d-after-region m5d-prefix-blocks m5d-region-start-p m5d-region-end-p))
    :do-not-induct t))))

(local
 (defthmd m5d-model-cursor-selects-literal-suffix-and-index
  (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
    (equal (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit))
           (list (m5d-remaining-plan pc ell pos limit) (m5d-pc-index pc ell pos i j k) age)))
  :hints (("Goal" :in-theory (e/d (m5d-logical-cursor m5d-pc-index m5d-pc-dim
                                  m5d-body-width m5d-within-block)
                  (m5d-source-block m5d-remaining-plan m5d-flat-index))
    :do-not-induct t))))

(defthmd m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix
  (let* ((view (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))
         (s (car view)) (tape (tp-get :tape s))
         (index (m5d-pc-index pc ell pos i j k))
         (block (m5d-source-block pc ell pos)))
    (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor s)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit)))
      (equal (m5d-inflight rom s)
             (tp-transaction (tp-decode block index)
                     (m5d-computational-prefix-at-site pc index ell pos rom tape) rom tape))))
  :hints (("Goal"
    :use (m5d-literal-active-transaction-from-reset-is-the-exact-canonical-model-prefix
          m5d-full-original-fresh-schedule-splits-at-the-fitted-clock-block
          m5d-real-source-block-is-the-head-of-the-remaining-plan
          m5d-model-cursor-selects-literal-suffix-and-index
          m5d-fitted-prior-blocks-form-a-proper-list
          (:instance m5d-explicit-prefix-of-an-appended-block-schedule
             (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
             (prefix (m5d-prior-clock-blocks pc ell pos))
             (suffix (m5d-remaining-plan pc ell pos limit))
             (index (m5d-pc-index pc ell pos i j k))))
    :in-theory (e/d (m5d-reference-cursor m5d-canonical-active-block
              m5d-computational-prefix-at-site m5d-live-coordinate-p)
              (m5d-pc-index m5d-pc-dim m5d-source-block m5d-remaining-plan m5d-pc-slot
               m5d-hardware-coordinate-p m5d-prior-clock-blocks s14-reference-span tp-reset
               (:e tp-reset) take nthcdr))
    :do-not-induct t)))
