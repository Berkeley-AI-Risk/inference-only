; The seven variable-operand issue sites have exact clocks within each program region.
(in-package "SV")
(include-book "fitted-trained-arithmetic-program-clock-budget" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defun ts-issue-layer-clock-of-site (pc head-or-row col pos)
 (case pc
   (8 (+ 674 (* 152 head-or-row)))
   (48 (+ 109456 (ts-awalk-span pos) (ts-scale-span pos) (ts-probs-time head-or-row col pos) 9))
   (52 (+ 109456 (ts-lprob-layer-span pos) (ts-vwalk-span pos) (* 128 head-or-row) 2))
   (65 (+ (ts-lfront-output-clock pos) 43008 674 (* 152 head-or-row)))
   (76 (+ (ts-lfront-output-clock pos) 279056 (* 192 head-or-row) 9))
   (82 (+ (ts-lfront-output-clock pos) 279056 (* 192 head-or-row) 58))
   (otherwise 0)))

(defun ts-issue-ranked-budget (pc age rank ell pos)
 (let* ((layout (acl2::m5d-layout pc))
        (plan (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))
        (block (car plan))
        (within (nfix (nth 3 layout))))
  (+ (* (- (acl2::tp-product (car block)) (1+ (nfix rank)))
        (acl2::tp-body-clocks (cadr block)))
     (acl2::tp-body-clocks (nthcdr within (cadr block)))
     (acl2::tp-plan-clocks (cdr plan))
     (- (nfix age)))))

(local (defthm ts-issue-flat-quotient-and-remainder
 (implies (and (natp q) (posp width) (natp within) (< within width))
   (and (equal (floor (+ within (* width q)) width) q)
        (equal (mod (+ within (* width q)) width) within)))
 :hints (("Goal" :nonlinearp t)) :rule-classes nil))

(defthmd ts-issue-the-local-budget-is-affine-in-its-row-major-rank
 (let* ((layout (acl2::m5d-layout pc))
        (plan (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))
        (dims (caar plan))
        (rank (+ k (* (or (caddr dims) 1) (+ j (* (or (cadr dims) 1) i)))))
        (width (len (cadar plan)))
        (within (nth 3 layout)))
   (implies (and (consp plan) (natp rank) (natp within) (< within width)
                 (equal (nth 2 layout) width))
      (equal (ts-issue-local-program-budget pc age i j k ell pos)
             (ts-issue-ranked-budget pc age rank ell pos))))
 :hints (("Goal" :use ((:instance ts-issue-flat-quotient-and-remainder
    (q (+ k (* (or (caddr (caar (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))) 1)
          (+ j (* (or (cadr (caar (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))) 1) i)))))
    (width (len (cadar (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))))
    (within (nth 3 (acl2::m5d-layout pc)))))
   :in-theory (union-theories '(ts-issue-local-program-budget ts-issue-ranked-budget acl2::m5d-clock-budget
       acl2::m5d-index-clocks acl2::m5d-flat-index nfix natp posp max endp car-cons cdr-cons
       (:type-prescription len) (:executable-counterpart binary-+) (:executable-counterpart equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-issue-the-pc8-static-loop-shape
 (let* ((pos (loghead 7 pos)) (ell (loghead 3 ell))
        (plan (acl2::m5d-local-blocks 8 (acl2::m5d-region-blocks 8 ell pos)))
        (block (car plan)))
   (and (equal (car block) '(64))
        (equal (len (cadr block)) 4)
        (equal (acl2::tp-body-clocks (cadr block)) 152)
        (consp plan)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc8-ranked-site-has-its-exact-clock
 (let ((pos (loghead 7 pos)) (ell (loghead 3 ell)) (rank (loghead 10 rank)))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-ranked-budget 8 2 rank ell pos)) (+ 674 (* 152 rank))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc48-static-loop-shape
 (let* ((pos (loghead 7 pos)) (ell (loghead 3 ell))
        (plan (acl2::m5d-local-blocks 48 (acl2::m5d-region-blocks 48 ell pos)))
        (block (car plan)))
   (and (equal (car block) (list 8 (1+ pos)))
        (equal (len (cadr block)) 3)
        (equal (acl2::tp-body-clocks (cadr block)) 24)
        (consp plan)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc48-ranked-site-has-its-exact-clock
 (let ((pos (loghead 7 pos)) (ell (loghead 3 ell)) (rank (loghead 10 rank)))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-ranked-budget 48 1 rank ell pos)) (+ 109465 (ts-awalk-span pos) (ts-scale-span pos) (* 24 rank))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc52-static-loop-shape
 (let* ((pos (loghead 7 pos)) (ell (loghead 3 ell))
        (plan (acl2::m5d-local-blocks 52 (acl2::m5d-region-blocks 52 ell pos)))
        (block (car plan)))
   (and (equal (car block) '(64))
        (equal (len (cadr block)) 1)
        (equal (acl2::tp-body-clocks (cadr block)) 128)
        (consp plan)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc52-ranked-site-has-its-exact-clock
 (let ((pos (loghead 7 pos)) (ell (loghead 3 ell)) (rank (loghead 10 rank)))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-ranked-budget 52 2 rank ell pos)) (+ 109458 (ts-lprob-layer-span pos) (ts-vwalk-span pos) (* 128 rank))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc65-static-loop-shape
 (let* ((pos (loghead 7 pos)) (ell (loghead 3 ell))
        (plan (acl2::m5d-local-blocks 65 (acl2::m5d-region-blocks 65 ell pos)))
        (block (car plan)))
   (and (equal (car block) '(64))
        (equal (len (cadr block)) 4)
        (equal (acl2::tp-body-clocks (cadr block)) 152)
        (consp plan)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc65-ranked-site-has-its-exact-clock
 (let ((pos (loghead 7 pos)) (ell (loghead 3 ell)) (rank (loghead 10 rank)))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-ranked-budget 65 2 rank ell pos)) (+ (ts-lfront-output-clock pos) 43682 (* 152 rank))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc76-static-loop-shape
 (let* ((pos (loghead 7 pos)) (ell (loghead 3 ell))
        (plan (acl2::m5d-local-blocks 76 (acl2::m5d-region-blocks 76 ell pos)))
        (block (car plan)))
   (and (equal (car block) '(172))
        (equal (len (cadr block)) 9)
        (equal (acl2::tp-body-clocks (cadr block)) 192)
        (consp plan)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc76-ranked-site-has-its-exact-clock
 (let ((pos (loghead 7 pos)) (ell (loghead 3 ell)) (rank (loghead 10 rank)))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-ranked-budget 76 1 rank ell pos)) (+ (ts-lfront-output-clock pos) 279065 (* 192 rank))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc82-static-loop-shape
 (let* ((pos (loghead 7 pos)) (ell (loghead 3 ell))
        (plan (acl2::m5d-local-blocks 82 (acl2::m5d-region-blocks 82 ell pos)))
        (block (car plan)))
   (and (equal (car block) '(172))
        (equal (len (cadr block)) 9)
        (equal (acl2::tp-body-clocks (cadr block)) 192)
        (consp plan)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc82-ranked-site-has-its-exact-clock
 (let ((pos (loghead 7 pos)) (ell (loghead 3 ell)) (rank (loghead 10 rank)))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-ranked-budget 82 2 rank ell pos)) (+ (ts-lfront-output-clock pos) 279114 (* 192 rank))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc96-static-loop-shape
 (let* ((pos (loghead 7 pos)) (ell (loghead 3 ell))
        (plan (acl2::m5d-local-blocks 96 (acl2::m5d-region-blocks 96 ell pos)))
        (block (car plan)))
   (and (equal (car block) '(64))
        (equal (len (cadr block)) 4)
        (equal (acl2::tp-body-clocks (cadr block)) 152)
        (consp plan)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-the-pc96-ranked-site-has-its-exact-clock
 (let ((pos (loghead 7 pos)) (ell (loghead 3 ell)) (rank (loghead 10 rank)))
   (equal (- 284832 (ts-issue-ranked-budget 96 2 rank ell pos)) (+ 674 (* 152 rank))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(local (fgl::def-fgl-thm ts-issue-probability-rank-fits-its-word
 (let ((pos (loghead 7 pos)) (col (loghead 7 col)) (row (loghead 3 row)))
   (implies (<= col pos) (unsigned-byte-p 10 (ts-grid-rank row col pos))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil))

(defthmd ts-issue-the-pc8-source-site-has-its-exact-program-clock
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 8 2 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 8 row 0 pos)))
 :hints (("Goal" :use ((:instance ts-issue-the-pc8-static-loop-shape (pos pos) (ell ell))
                 (:instance ts-issue-the-pc8-ranked-site-has-its-exact-clock (rank row))
                 (:instance ts-issue-the-local-budget-is-affine-in-its-row-major-rank
                    (pc 8) (age 2) (i row) (j 0) (k 0))
                 )
   :in-theory (union-theories '(acl2::loghead-identity ts-grid-rank ts-probs-time
      ts-issue-layer-clock-of-site unsigned-byte-p integer-range-p natp
      car-cons cdr-cons acl2::unicity-of-0 acl2::commutativity-of-+ acl2::|(* 1 x)| acl2::fix acl2::associativity-of-+
      acl2::commutativity-of-* acl2::fold-consts-in-+
      (:e expt) (:e equal) (:e <) (:e integerp) (:e binary-*) (:e binary-+)
      (:e nth) (:e acl2::m5d-layout))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-issue-the-pc48-source-site-has-its-exact-program-clock
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 3 row) (unsigned-byte-p 7 col) (<= col pos))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 48 1 row col 0 ell pos))
          (ts-issue-layer-clock-of-site 48 row col pos)))
 :hints (("Goal" :use ((:instance ts-issue-the-pc48-static-loop-shape (pos pos) (ell ell))
                 (:instance ts-issue-the-pc48-ranked-site-has-its-exact-clock (rank (ts-grid-rank row col pos)))
                 (:instance ts-issue-the-local-budget-is-affine-in-its-row-major-rank
                    (pc 48) (age 1) (i row) (j col) (k 0))
                 ts-issue-probability-rank-fits-its-word)
   :in-theory (union-theories '(acl2::loghead-identity ts-grid-rank ts-probs-time
      ts-issue-layer-clock-of-site unsigned-byte-p integer-range-p natp
      car-cons cdr-cons acl2::unicity-of-0 acl2::commutativity-of-+ acl2::|(* 1 x)| acl2::fix acl2::associativity-of-+
      acl2::commutativity-of-* acl2::fold-consts-in-+
      (:e expt) (:e equal) (:e <) (:e integerp) (:e binary-*) (:e binary-+)
      (:e nth) (:e acl2::m5d-layout))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-issue-the-pc52-source-site-has-its-exact-program-clock
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 52 2 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 52 row 0 pos)))
 :hints (("Goal" :use ((:instance ts-issue-the-pc52-static-loop-shape (pos pos) (ell ell))
                 (:instance ts-issue-the-pc52-ranked-site-has-its-exact-clock (rank row))
                 (:instance ts-issue-the-local-budget-is-affine-in-its-row-major-rank
                    (pc 52) (age 2) (i row) (j 0) (k 0))
                 )
   :in-theory (union-theories '(acl2::loghead-identity ts-grid-rank ts-probs-time
      ts-issue-layer-clock-of-site unsigned-byte-p integer-range-p natp
      car-cons cdr-cons acl2::unicity-of-0 acl2::commutativity-of-+ acl2::|(* 1 x)| acl2::fix acl2::associativity-of-+
      acl2::commutativity-of-* acl2::fold-consts-in-+
      (:e expt) (:e equal) (:e <) (:e integerp) (:e binary-*) (:e binary-+)
      (:e nth) (:e acl2::m5d-layout))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-issue-the-pc65-source-site-has-its-exact-program-clock
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 65 2 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 65 row 0 pos)))
 :hints (("Goal" :use ((:instance ts-issue-the-pc65-static-loop-shape (pos pos) (ell ell))
                 (:instance ts-issue-the-pc65-ranked-site-has-its-exact-clock (rank row))
                 (:instance ts-issue-the-local-budget-is-affine-in-its-row-major-rank
                    (pc 65) (age 2) (i row) (j 0) (k 0))
                 )
   :in-theory (union-theories '(acl2::loghead-identity ts-grid-rank ts-probs-time
      ts-issue-layer-clock-of-site unsigned-byte-p integer-range-p natp
      car-cons cdr-cons acl2::unicity-of-0 acl2::commutativity-of-+ acl2::|(* 1 x)| acl2::fix acl2::associativity-of-+
      acl2::commutativity-of-* acl2::fold-consts-in-+
      (:e expt) (:e equal) (:e <) (:e integerp) (:e binary-*) (:e binary-+)
      (:e nth) (:e acl2::m5d-layout))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-issue-the-pc76-source-site-has-its-exact-program-clock
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 8 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 76 1 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 76 row 0 pos)))
 :hints (("Goal" :use ((:instance ts-issue-the-pc76-static-loop-shape (pos pos) (ell ell))
                 (:instance ts-issue-the-pc76-ranked-site-has-its-exact-clock (rank row))
                 (:instance ts-issue-the-local-budget-is-affine-in-its-row-major-rank
                    (pc 76) (age 1) (i row) (j 0) (k 0))
                 )
   :in-theory (union-theories '(acl2::loghead-identity ts-grid-rank ts-probs-time
      ts-issue-layer-clock-of-site unsigned-byte-p integer-range-p natp
      car-cons cdr-cons acl2::unicity-of-0 acl2::commutativity-of-+ acl2::|(* 1 x)| acl2::fix acl2::associativity-of-+
      acl2::commutativity-of-* acl2::fold-consts-in-+
      (:e expt) (:e equal) (:e <) (:e integerp) (:e binary-*) (:e binary-+)
      (:e nth) (:e acl2::m5d-layout))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-issue-the-pc82-source-site-has-its-exact-program-clock
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 8 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 82 2 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 82 row 0 pos)))
 :hints (("Goal" :use ((:instance ts-issue-the-pc82-static-loop-shape (pos pos) (ell ell))
                 (:instance ts-issue-the-pc82-ranked-site-has-its-exact-clock (rank row))
                 (:instance ts-issue-the-local-budget-is-affine-in-its-row-major-rank
                    (pc 82) (age 2) (i row) (j 0) (k 0))
                 )
   :in-theory (union-theories '(acl2::loghead-identity ts-grid-rank ts-probs-time
      ts-issue-layer-clock-of-site unsigned-byte-p integer-range-p natp
      car-cons cdr-cons acl2::unicity-of-0 acl2::commutativity-of-+ acl2::|(* 1 x)| acl2::fix acl2::associativity-of-+
      acl2::commutativity-of-* acl2::fold-consts-in-+
      (:e expt) (:e equal) (:e <) (:e integerp) (:e binary-*) (:e binary-+)
      (:e nth) (:e acl2::m5d-layout))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-issue-the-pc96-source-site-has-its-exact-program-clock
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row))
   (equal (- 284832 (ts-issue-local-program-budget 96 2 row 0 0 ell pos))
          (+ 674 (* 152 row))))
 :hints (("Goal" :use ((:instance ts-issue-the-pc96-static-loop-shape (pos pos) (ell ell))
                 (:instance ts-issue-the-pc96-ranked-site-has-its-exact-clock (rank row))
                 (:instance ts-issue-the-local-budget-is-affine-in-its-row-major-rank
                    (pc 96) (age 2) (i row) (j 0) (k 0))
                 )
   :in-theory (union-theories '(acl2::loghead-identity ts-grid-rank ts-probs-time
      ts-issue-layer-clock-of-site unsigned-byte-p integer-range-p natp
      car-cons cdr-cons acl2::unicity-of-0 acl2::commutativity-of-+ acl2::|(* 1 x)| acl2::fix acl2::associativity-of-+
      acl2::commutativity-of-* acl2::fold-consts-in-+
      (:e expt) (:e equal) (:e <) (:e integerp) (:e binary-*) (:e binary-+)
      (:e nth) (:e acl2::m5d-layout))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
