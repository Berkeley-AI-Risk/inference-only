; Bind an observed fitted request coordinate to the certified issue offset.
(in-package "SV")
(include-book "fitted-trained-reached-tape-and-coordinate" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-issue-variable-site-p (pc age)
 (or (and (equal age 1) (member-equal pc '(48 76)))
     (and (equal age 2) (member-equal pc '(8 52 65 82 96)))))

(defun ts-issue-site-geometry-p (pc i j k pos)
 (and (equal k 0)
      (if (equal pc 48) (and (unsigned-byte-p 3 i) (unsigned-byte-p 7 j) (<= j pos))
        (and (equal j 0) (if (member-equal pc '(76 82)) (and (unsigned-byte-p 8 i) (< i 172))
                          (unsigned-byte-p 6 i))))))

(fgl::def-fgl-thm ts-issue-the-fitted-decodes-exact-loop-extents-at-each-variable-site
 (let* ((pc (loghead 8 pc)) (age (loghead 7 age)) (i (loghead 9 i))
        (j (loghead 8 j)) (k (loghead 3 k)) (ell (loghead 3 ell))
        (pos (loghead 7 pos)) (limit (loghead 7 limit))
        (s (list 1 0 pc age i j k ell pos limit)))
   (implies (and (ts-issue-variable-site-p pc age) (s14-progress-domain s))
      (and (ts-issue-site-geometry-p pc i j k pos) (< ell 5)
           (<= pos limit) (implies (equal pc 96) (and (equal pos limit) (equal ell 0))))))
 :counterexample-analysis-enabledp nil :rule-classes nil)

(defthmd ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
 (let ((pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s))
       (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (ts-issue-variable-site-p pc age))
   (and (ts-issue-site-geometry-p pc i j k pos)
        (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
        (< ell 5) (<= pos limit) (implies (equal pc 96) (and (equal pos limit) (equal ell 0))))))
 :hints (("Goal" :use (
     (:instance ts-run-source-domain-implies-the-physical-counter-widths
        (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s))
        (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
     (:instance ts-issue-the-fitted-decodes-exact-loop-extents-at-each-variable-site
        (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s))
        (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
   :expand ((ts-body-canonical-active-p s))
   :in-theory (union-theories '(ts-issue-variable-site-p member-equal acl2::loghead-identity
              (:e member-equal) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-issue-coordinate-clock (first s)
 (let ((pc (nth 2 s)) (row (nth 4 s)) (col (nth 5 s)) (ell (nth 7 s)) (pos (nth 8 s)))
   (+ (ts-lpos-prefix-clock first (- pos first))
      (if (equal pc 96)
          (+ (ts-lpos-end-clock pos) 674 (* 152 row))
        (+ 520 (* ell (ts-lfront-layer-clock pos))
           (ts-issue-layer-clock-of-site pc row col pos))))))

(local (defthmd ts-issue-active-sites-have-a-program-block
 (implies (and (natp pc) (< pc 104) (natp ell) (< ell 5) (natp pos) (< pos 128))
   (consp (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos))))
 :hints (("Goal" :use ((:instance acl2::m5d-source-row-identifies-current-and-following-blocks
      (acl2::pc pc) (acl2::ell ell) (acl2::pos pos)))
   :in-theory (union-theories '(acl2::m5d-row-law acl2::m5d-region-blocks)
                (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-request-clock-at-pc8
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
               (<= first pos) (<= pos limit) (unsigned-byte-p 3 ell) (< ell 5)
               (unsigned-byte-p 6 row))
    (equal (- (ts-deadline-budget (ts-run-initial first limit))
              (ts-deadline-budget (list 1 0 8 2 row 0 0 ell pos limit)))
           (+ (ts-lpos-prefix-clock first (- pos first)) (+ 520 (* ell (ts-lfront-layer-clock pos)) (ts-issue-layer-clock-of-site 8 row 0 pos)))))
 :hints (("Goal" :use (
     (:instance ts-issue-active-sites-have-a-program-block (pc 8) (ell ell))
     ts-issue-the-position-entries-are-separated-by-their-exact-prefix-clock
     (:instance ts-issue-the-budget-difference-for-an-in-layer-site-is-its-position-relative-clock (pc 8) (age 2) (i row) (j 0) (k 0))
     (:instance ts-issue-the-pc8-source-site-has-its-exact-program-clock (ell ell)))
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
     (:type-prescription ts-deadline-budget)
     acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
     (:e <) (:e equal) (:e expt) (:e integerp) (:e natp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-request-clock-at-pc48
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
               (<= first pos) (<= pos limit) (unsigned-byte-p 3 ell) (< ell 5)
               (unsigned-byte-p 3 row) (unsigned-byte-p 7 col) (<= col pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit))
              (ts-deadline-budget (list 1 0 48 1 row col 0 ell pos limit)))
           (+ (ts-lpos-prefix-clock first (- pos first)) (+ 520 (* ell (ts-lfront-layer-clock pos)) (ts-issue-layer-clock-of-site 48 row col pos)))))
 :hints (("Goal" :use (
     (:instance ts-issue-active-sites-have-a-program-block (pc 48) (ell ell))
     ts-issue-the-position-entries-are-separated-by-their-exact-prefix-clock
     (:instance ts-issue-the-budget-difference-for-an-in-layer-site-is-its-position-relative-clock (pc 48) (age 1) (i row) (j col) (k 0))
     (:instance ts-issue-the-pc48-source-site-has-its-exact-program-clock (ell ell)))
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
     (:type-prescription ts-deadline-budget)
     acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
     (:e <) (:e equal) (:e expt) (:e integerp) (:e natp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-request-clock-at-pc52
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
               (<= first pos) (<= pos limit) (unsigned-byte-p 3 ell) (< ell 5)
               (unsigned-byte-p 6 row))
    (equal (- (ts-deadline-budget (ts-run-initial first limit))
              (ts-deadline-budget (list 1 0 52 2 row 0 0 ell pos limit)))
           (+ (ts-lpos-prefix-clock first (- pos first)) (+ 520 (* ell (ts-lfront-layer-clock pos)) (ts-issue-layer-clock-of-site 52 row 0 pos)))))
 :hints (("Goal" :use (
     (:instance ts-issue-active-sites-have-a-program-block (pc 52) (ell ell))
     ts-issue-the-position-entries-are-separated-by-their-exact-prefix-clock
     (:instance ts-issue-the-budget-difference-for-an-in-layer-site-is-its-position-relative-clock (pc 52) (age 2) (i row) (j 0) (k 0))
     (:instance ts-issue-the-pc52-source-site-has-its-exact-program-clock (ell ell)))
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
     (:type-prescription ts-deadline-budget)
     acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
     (:e <) (:e equal) (:e expt) (:e integerp) (:e natp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-request-clock-at-pc65
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
               (<= first pos) (<= pos limit) (unsigned-byte-p 3 ell) (< ell 5)
               (unsigned-byte-p 6 row))
    (equal (- (ts-deadline-budget (ts-run-initial first limit))
              (ts-deadline-budget (list 1 0 65 2 row 0 0 ell pos limit)))
           (+ (ts-lpos-prefix-clock first (- pos first)) (+ 520 (* ell (ts-lfront-layer-clock pos)) (ts-issue-layer-clock-of-site 65 row 0 pos)))))
 :hints (("Goal" :use (
     (:instance ts-issue-active-sites-have-a-program-block (pc 65) (ell ell))
     ts-issue-the-position-entries-are-separated-by-their-exact-prefix-clock
     (:instance ts-issue-the-budget-difference-for-an-in-layer-site-is-its-position-relative-clock (pc 65) (age 2) (i row) (j 0) (k 0))
     (:instance ts-issue-the-pc65-source-site-has-its-exact-program-clock (ell ell)))
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
     (:type-prescription ts-deadline-budget)
     acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
     (:e <) (:e equal) (:e expt) (:e integerp) (:e natp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-request-clock-at-pc76
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
               (<= first pos) (<= pos limit) (unsigned-byte-p 3 ell) (< ell 5)
               (unsigned-byte-p 8 row))
    (equal (- (ts-deadline-budget (ts-run-initial first limit))
              (ts-deadline-budget (list 1 0 76 1 row 0 0 ell pos limit)))
           (+ (ts-lpos-prefix-clock first (- pos first)) (+ 520 (* ell (ts-lfront-layer-clock pos)) (ts-issue-layer-clock-of-site 76 row 0 pos)))))
 :hints (("Goal" :use (
     (:instance ts-issue-active-sites-have-a-program-block (pc 76) (ell ell))
     ts-issue-the-position-entries-are-separated-by-their-exact-prefix-clock
     (:instance ts-issue-the-budget-difference-for-an-in-layer-site-is-its-position-relative-clock (pc 76) (age 1) (i row) (j 0) (k 0))
     (:instance ts-issue-the-pc76-source-site-has-its-exact-program-clock (ell ell)))
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
     (:type-prescription ts-deadline-budget)
     acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
     (:e <) (:e equal) (:e expt) (:e integerp) (:e natp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-request-clock-at-pc82
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
               (<= first pos) (<= pos limit) (unsigned-byte-p 3 ell) (< ell 5)
               (unsigned-byte-p 8 row))
    (equal (- (ts-deadline-budget (ts-run-initial first limit))
              (ts-deadline-budget (list 1 0 82 2 row 0 0 ell pos limit)))
           (+ (ts-lpos-prefix-clock first (- pos first)) (+ 520 (* ell (ts-lfront-layer-clock pos)) (ts-issue-layer-clock-of-site 82 row 0 pos)))))
 :hints (("Goal" :use (
     (:instance ts-issue-active-sites-have-a-program-block (pc 82) (ell ell))
     ts-issue-the-position-entries-are-separated-by-their-exact-prefix-clock
     (:instance ts-issue-the-budget-difference-for-an-in-layer-site-is-its-position-relative-clock (pc 82) (age 2) (i row) (j 0) (k 0))
     (:instance ts-issue-the-pc82-source-site-has-its-exact-program-clock (ell ell)))
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
     (:type-prescription ts-deadline-budget)
     acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
     (:e <) (:e equal) (:e expt) (:e integerp) (:e natp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-request-clock-at-pc96
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
               (<= first pos) (<= pos limit) (equal pos limit)
               (unsigned-byte-p 6 row))
    (equal (- (ts-deadline-budget (ts-run-initial first limit))
              (ts-deadline-budget (list 1 0 96 2 row 0 0 0 pos limit)))
           (+ (ts-lpos-prefix-clock first (- pos first)) (+ (ts-lpos-end-clock pos) 674 (* 152 row)))))
 :hints (("Goal" :use (
     (:instance ts-issue-active-sites-have-a-program-block (pc 96) (ell 0))
     ts-issue-the-position-entries-are-separated-by-their-exact-prefix-clock
     (:instance ts-issue-the-head-site-budget-gives-its-head-relative-clock (pc 96) (age 2) (i row) (j 0) (k 0) (ell 0))
     (:instance ts-issue-the-pc96-source-site-has-its-exact-program-clock (ell 0)))
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
     (:type-prescription ts-deadline-budget)
     acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
     (:e <) (:e equal) (:e expt) (:e integerp) (:e natp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-fitted-coordinate-clock-case-8
 (let ((pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (equal (nth 2 s) 8) (equal (nth 3 s) 2)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s))))
 :hints (("Goal" :use (ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
     (:instance ts-issue-the-request-clock-at-pc8
                  (row (nth 4 s))  (ell (nth 7 s))
                  (pos (nth 8 s)) (limit (nth 9 s))))
   :in-theory (union-theories '(ts-body-canonical-active-p ts-issue-variable-site-p ts-issue-site-geometry-p
      ts-issue-coordinate-clock member-equal (:e nth) (:e equal) (:e <) (:e binary-+)
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::fold-consts-in-+)
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-fitted-coordinate-clock-case-48
 (let ((pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (equal (nth 2 s) 48) (equal (nth 3 s) 1)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s))))
 :hints (("Goal" :use (ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
     (:instance ts-issue-the-request-clock-at-pc48
                  (row (nth 4 s)) (col (nth 5 s)) (ell (nth 7 s))
                  (pos (nth 8 s)) (limit (nth 9 s))))
   :in-theory (union-theories '(ts-body-canonical-active-p ts-issue-variable-site-p ts-issue-site-geometry-p
      ts-issue-coordinate-clock member-equal (:e nth) (:e equal) (:e <) (:e binary-+)
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::fold-consts-in-+)
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-fitted-coordinate-clock-case-52
 (let ((pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (equal (nth 2 s) 52) (equal (nth 3 s) 2)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s))))
 :hints (("Goal" :use (ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
     (:instance ts-issue-the-request-clock-at-pc52
                  (row (nth 4 s))  (ell (nth 7 s))
                  (pos (nth 8 s)) (limit (nth 9 s))))
   :in-theory (union-theories '(ts-body-canonical-active-p ts-issue-variable-site-p ts-issue-site-geometry-p
      ts-issue-coordinate-clock member-equal (:e nth) (:e equal) (:e <) (:e binary-+)
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::fold-consts-in-+)
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-fitted-coordinate-clock-case-65
 (let ((pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (equal (nth 2 s) 65) (equal (nth 3 s) 2)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s))))
 :hints (("Goal" :use (ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
     (:instance ts-issue-the-request-clock-at-pc65
                  (row (nth 4 s))  (ell (nth 7 s))
                  (pos (nth 8 s)) (limit (nth 9 s))))
   :in-theory (union-theories '(ts-body-canonical-active-p ts-issue-variable-site-p ts-issue-site-geometry-p
      ts-issue-coordinate-clock member-equal (:e nth) (:e equal) (:e <) (:e binary-+)
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::fold-consts-in-+)
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-fitted-coordinate-clock-case-76
 (let ((pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (equal (nth 2 s) 76) (equal (nth 3 s) 1)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s))))
 :hints (("Goal" :use (ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
     (:instance ts-issue-the-request-clock-at-pc76
                  (row (nth 4 s))  (ell (nth 7 s))
                  (pos (nth 8 s)) (limit (nth 9 s))))
   :in-theory (union-theories '(ts-body-canonical-active-p ts-issue-variable-site-p ts-issue-site-geometry-p
      ts-issue-coordinate-clock member-equal (:e nth) (:e equal) (:e <) (:e binary-+)
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::fold-consts-in-+)
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-fitted-coordinate-clock-case-82
 (let ((pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (equal (nth 2 s) 82) (equal (nth 3 s) 2)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s))))
 :hints (("Goal" :use (ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
     (:instance ts-issue-the-request-clock-at-pc82
                  (row (nth 4 s))  (ell (nth 7 s))
                  (pos (nth 8 s)) (limit (nth 9 s))))
   :in-theory (union-theories '(ts-body-canonical-active-p ts-issue-variable-site-p ts-issue-site-geometry-p
      ts-issue-coordinate-clock member-equal (:e nth) (:e equal) (:e <) (:e binary-+)
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::fold-consts-in-+)
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-fitted-coordinate-clock-case-96
 (let ((pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (equal (nth 2 s) 96) (equal (nth 3 s) 2)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s))))
 :hints (("Goal" :use (ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
     (:instance ts-issue-the-request-clock-at-pc96
                  (row (nth 4 s))  
                  (pos (nth 8 s)) (limit (nth 9 s))))
   :in-theory (union-theories '(ts-body-canonical-active-p ts-issue-variable-site-p ts-issue-site-geometry-p
      ts-issue-coordinate-clock member-equal (:e nth) (:e equal) (:e <) (:e binary-+)
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::fold-consts-in-+)
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-issue-the-variable-site-coordinate-determines-the-request-clock
 (let ((pc (nth 2 s)) (age (nth 3 s)) (pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (ts-issue-variable-site-p pc age)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s))))
 :hints (("Goal" :use (ts-issue-the-fitted-coordinate-clock-case-8 ts-issue-the-fitted-coordinate-clock-case-48 ts-issue-the-fitted-coordinate-clock-case-52 ts-issue-the-fitted-coordinate-clock-case-65 ts-issue-the-fitted-coordinate-clock-case-76 ts-issue-the-fitted-coordinate-clock-case-82 ts-issue-the-fitted-coordinate-clock-case-96)
   :in-theory (union-theories '(ts-issue-variable-site-p member-equal (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-length-of-an-indexed-prefix
 (implies (natp n) (equal (len (ts-fb-ticks n k raw)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k raw)
   :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-next-fitted-variable-operand-is-at-its-certified-clock
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (history (ts-fb-ticks n 0 pins))
        (s (ts-body-state (ts-mp-env-at n pins start))))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (posp n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                 (ts-nc-live-window-p n pins start)
                 (ts-exp-contacts-p history start)
                 (ts-issue-variable-site-p (nth 2 s) (nth 3 s)))
     (and (ts-body-canonical-active-p s)
          (equal (ts-issue-coordinate-clock cached s) n)
          (<= cached (nth 8 s))
          (equal (nth 9 s) limit))))
 :hints (("Goal" :use (
     ts-issue-the-fitted-coordinate-at-the-next-edge-follows-the-qualified-prefix
     ts-issue-the-request-entry-has-legal-start-and-limit
     (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
     (:instance ts-issue-the-length-of-an-indexed-prefix (k 0) (raw pins))
     (:instance ts-issue-the-reached-coordinate-identifies-the-elapsed-clocks-and-position-range
          (s (ts-run-initial cached (ts-lpos-request-limit regs))) (pins (ts-fb-ticks n 0 pins)))
     (:instance ts-issue-the-variable-site-coordinate-determines-the-request-clock
          (first cached) (s (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))))
   :in-theory (union-theories '(posp natp unsigned-byte-p integer-range-p (:e expt) ts-run-initial nth car-cons cdr-cons (:type-prescription ts-deadline-budget)
     (:e zp) (:e binary-+) (:e integerp) (:e equal) (:e <) (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
