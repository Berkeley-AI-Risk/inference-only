(in-package "SV")
(include-book "source-pre-head-reference-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "accesses/accesses" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-arguments/cursor-arguments" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defund s03-site-instruction-matches-table-p (pc ell pos)
  (equal (nth (acl2::m5d-within-block pc) (cadr (acl2::m5d-source-block pc ell pos)))
         (nth pc *s14-pc-insns*))))

(local (defun s03-instruction-sites-agree-p (count ell pos)
  (if (zp count) t
    (and (s03-site-instruction-matches-table-p (1- count) ell pos)
         (s03-instruction-sites-agree-p (1- count) ell pos)))))

(local (defun s03-instructions-agree-at-positions-p (count ell)
  (if (zp count) t
    (and (s03-instruction-sites-agree-p 98 ell (1- count))
         (s03-instructions-agree-at-positions-p (1- count) ell)))))

(local (defun s03-instructions-agree-in-layers-p (count)
  (if (zp count) t
    (and (s03-instructions-agree-at-positions-p 128 (1- count))
         (s03-instructions-agree-in-layers-p (1- count))))))

(local (defthmd s03-the-reference-template-table-agrees-before-the-vocabulary-head-for-the-whole-layer-position-grid
  (s03-instructions-agree-in-layers-p 5)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-instructions-agree-in-layers-p)) (theory 'minimal-theory))))))

(local (defthmd s03-a-checked-layer-reference-instruction-table-covers-each-smaller-layer
  (implies (and (natp ell) (< ell count) (natp count) (s03-instructions-agree-in-layers-p count))
    (s03-instructions-agree-at-positions-p 128 ell))
  :hints (("Goal" :induct (s03-instructions-agree-in-layers-p count)
           :in-theory (e/d (s03-instructions-agree-in-layers-p) (s03-instructions-agree-at-positions-p))))))

(local (defthmd s03-a-checked-position-reference-instruction-table-covers-each-smaller-position
  (implies (and (natp pos) (< pos count) (natp count) (s03-instructions-agree-at-positions-p count ell))
    (s03-instruction-sites-agree-p 98 ell pos))
  :hints (("Goal" :induct (s03-instructions-agree-at-positions-p count ell)
           :in-theory (e/d (s03-instructions-agree-at-positions-p) (s03-instruction-sites-agree-p))))))

(local (defthmd s03-a-checked-reference-instruction-row-covers-each-smaller-pc
  (implies (and (natp pc) (< pc count) (natp count) (s03-instruction-sites-agree-p count ell pos))
    (s03-site-instruction-matches-table-p pc ell pos))
  :hints (("Goal" :induct (s03-instruction-sites-agree-p count ell pos)
           :in-theory (e/d (s03-instruction-sites-agree-p) (s03-site-instruction-matches-table-p))))))

(local (defthmd s03-an-active-source-coordinate-decodes-the-instruction-from-the-fitted-access-table
  (let* ((block (acl2::m5d-source-block pc ell pos))
         (index (acl2::m5d-pc-index pc ell pos i j k)))
    (implies (and (< pc 98) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
      (equal (car (acl2::tp-decode block index)) (nth pc *s14-pc-insns*))))
  :hints (("Goal"
           :use (s03-the-reference-template-table-agrees-before-the-vocabulary-head-for-the-whole-layer-position-grid
                 (:instance s03-a-checked-layer-reference-instruction-table-covers-each-smaller-layer (count 5))
                 (:instance s03-a-checked-position-reference-instruction-table-covers-each-smaller-position (count 128))
                 (:instance s03-a-checked-reference-instruction-row-covers-each-smaller-pc (count 98))
                 (:instance acl2::m5d-live-index-and-slot-of-current-plan
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
                 (:instance acl2::m5d-source-current-block-and-extents
                            (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
                 (:instance acl2::m5d-flat-index-selects-the-source-instruction
                            (acl2::b (acl2::m5d-source-block pc ell pos)) (acl2::off (acl2::m5d-within-block pc))
                            (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ni (acl2::m5d-pc-dim pc ell pos 0))
                            (acl2::nj (acl2::m5d-pc-dim pc ell pos 1))
                            (acl2::nk (acl2::m5d-pc-dim pc ell pos 2))))
           :in-theory (union-theories '(s03-site-instruction-matches-table-p acl2::m5d-live-coordinate-p
                                        acl2::m5d-hardware-coordinate-p acl2::m5d-live-law acl2::m5d-pc-index
                                        nth car-cons cdr-cons (:e equal) (:e <) (:e natp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-sampled-and-greedy-heads-use-the-same-decoded-block-index-and-age
  (implies (and (acl2::s03-reference-core-matches-p sampled greedy tail)
                (consp (acl2::tp-get :plan sampled)))
    (and (equal (car (acl2::tp-get :plan sampled)) (car (acl2::tp-get :plan greedy)))
         (equal (acl2::tp-get :index sampled) (acl2::tp-get :index greedy))
         (equal (acl2::tp-get :age sampled) (acl2::tp-get :age greedy))))
  :hints (("Goal"
           :in-theory (e/d (acl2::s03-reference-core-matches-p acl2::s03-reference-core-data binary-append)
                           (acl2::tp-get))
           :do-not-induct t))))

(local (defthmd s03-a-running-source-coordinate-projects-to-its-current-reference-plan-index-and-age
  (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
    (equal (acl2::m5d-logical-cursor (list 1 0 pc age i j k ell pos limit))
           (list (acl2::m5d-remaining-plan pc ell pos limit) (acl2::m5d-pc-index pc ell pos i j k) age)))
  :hints (("Goal" :in-theory (e/d (acl2::m5d-logical-cursor acl2::m5d-pc-index acl2::m5d-pc-dim
                                  acl2::m5d-body-width acl2::m5d-within-block)
                                 (acl2::m5d-source-block acl2::m5d-remaining-plan acl2::m5d-flat-index))
           :do-not-induct t))))

(local (defthm s03-two-three-field-projections-of-the-same-cursor-agree-componentwise
  (implies (and (equal decoded (list plan index age))
                (equal decoded (list other-plan other-index other-age)))
    (and (equal plan other-plan) (equal index other-index) (equal age other-age)))
  :hints (("Goal" :in-theory (enable cons-equal)))
  :rule-classes nil))

(local (defthmd s03-a-running-sampled-reference-cursor-selects-the-source-block-and-flat-index
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (index (acl2::m5d-pc-index pc ell pos i j k))
       (block (acl2::m5d-source-block pc ell pos)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (consp (acl2::tp-get :plan sampled)))
      (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
           (equal (car (acl2::tp-get :plan sampled)) block)
           (equal (nfix (acl2::tp-get :index sampled)) index)
           (equal (acl2::tp-get :age sampled) age))))
  :hints (("Goal"
           :use (s03-the-sampled-and-greedy-heads-use-the-same-decoded-block-index-and-age
                 s03-a-running-source-coordinate-projects-to-its-current-reference-plan-index-and-age
                 m5d-running-hardware-has-the-source-coordinate
                 (:instance s03-two-three-field-projections-of-the-same-cursor-agree-componentwise
                            (decoded (acl2::m5d-logical-cursor (s03-pre-head-saved-cursor prior)))
                            (plan (acl2::tp-get :plan greedy)) (index (acl2::tp-get :index greedy))
                            (age (acl2::tp-get :age greedy))
                            (other-plan (acl2::m5d-remaining-plan pc ell pos limit))
                            (other-index (acl2::m5d-pc-index pc ell pos i j k)) (other-age age))
                 (:instance acl2::m5d-source-current-block-and-extents
                            (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
                 (:instance acl2::m5d-live-index-and-slot-of-current-plan
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p acl2::s03-sampled-core-fresh-shadow-p
                                        acl2::m5d-reference-cursor acl2::m5d-live-coordinate-p acl2::m5d-live-law
                                        cons-equal car-cons cdr-cons nfix natp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-current-source-index-has-the-decoder-selected-retirement-age
  (b* ((block (acl2::m5d-source-block pc ell pos))
       (decoded (acl2::tp-decode block (acl2::m5d-pc-index pc ell pos i j k))))
    (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
      (equal (acl2::tp-slot (caar decoded))
             (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 128 8))))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 (:instance acl2::m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
           :in-theory (union-theories '(acl2::m5d-pc-slot m5d-clock-signals-p
                                        nth car-cons cdr-cons (:e zp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (extents (car (acl2::m5d-source-block pc ell pos))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (and (equal (car decoded) (nth pc *s14-pc-insns*))
           (equal (cadr decoded)
                  (list* (cons 'acl2::ell ell) (cons 'acl2::pos pos)
                         (acl2::m5d-loop-bindings extents i j k)))
           (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
           (equal (acl2::tp-get :age sampled) age)
           (equal (acl2::tp-slot (caar decoded))
                  (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 128 8)))))
  :hints (("Goal"
           :use (s03-an-active-source-coordinate-decodes-the-instruction-from-the-fitted-access-table
                 s03-a-running-sampled-reference-cursor-selects-the-source-block-and-flat-index
                 s03-the-current-source-index-has-the-decoder-selected-retirement-age
                 (:instance acl2::m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p acl2::s03-sampled-decoded-instruction
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
