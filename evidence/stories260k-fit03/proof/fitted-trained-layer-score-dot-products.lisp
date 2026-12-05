; Connect the fitted score traversal in any layer to the executable dot products.
(in-package "SV")
(include-book "fitted-trained-layer-front-through-cache" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reached-score-maximum" :dir :fit14-accepted :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(local (defun ts-latt-count (n) (if (zp n) 0 (1+ (ts-latt-count (1- n))))))

(defun ts-latt-model-query (head inner ram tape)
 (ts-rmodel-read :q (+ (* 8 head) inner) ram tape))
(defun ts-latt-model-cache (value head col inner ell ram tape)
 (acl2::tp-read (list (if value :vc :kc) ell col (+ (* 8 (floor head 2)) inner))
    ram (acl2::stories260k-fixed-rom) tape))
(defun ts-latt-point-p (head col inner pos)
 (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos) (unsigned-byte-p 3 inner)))
(defun-sk ts-latt-score-inputs-agree-p (ell pos prior ram tape)
 (forall (head col inner)
  (implies (ts-latt-point-p head col inner pos)
   (let ((q (ts-latt-model-query head inner ram tape))
         (key (ts-latt-model-cache nil head col inner ell ram tape)))
    (and (signed-byte-p 16 q) (signed-byte-p 16 key)
         (equal (ts-aframe-query head inner prior) (loghead 40 q))
         (equal (ts-kbus-original nil head col inner ell prior) (loghead 16 key))))))
 :rewrite :direct)

(local (fgl::def-fgl-thm ts-latt-previous-point-bits
 (let ((h (loghead 3 h)) (j (loghead 7 j)) (i (loghead 3 i)) (p (loghead 7 p)))
 (implies (and (ts-latt-point-p h j i p) (not (ts-adot-first h j i)))
  (ts-latt-point-p (ts-adot-h h j i) (ts-adot-j j i p) (ts-adot-i i) p)))
 :rule-classes nil))
(local (defthmd ts-latt-previous-point
 (implies (and (ts-latt-point-p h j i p) (unsigned-byte-p 7 p) (not (ts-adot-first h j i)))
  (ts-latt-point-p (ts-adot-h h j i) (ts-adot-j j i p) (ts-adot-i i) p))
 :hints (("Goal" :use (ts-latt-previous-point-bits)
   :in-theory (union-theories '(ts-latt-point-p acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-latt-binary-query
 (unsigned-byte-p 40 (loghead 40 x))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-latt-binary-cache
 (unsigned-byte-p 16 (loghead 16 x))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd ts-latt-bounded-score-point
 (implies (and (ts-latt-point-p h j i pos) (unsigned-byte-p 7 pos)) (ts-adot-bounded h j i pos))
 :hints (("Goal" :in-theory (enable ts-latt-point-p ts-adot-bounded unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-latt-score-point-ready
 (implies (and (ts-latt-score-inputs-agree-p ell pos prior ram tape)
               (ts-latt-point-p h j i pos) (unsigned-byte-p 7 pos))
   (and (ts-adot-bounded h j i pos) (ts-adot-input-p h j i ell prior)))
 :hints (("Goal" :use (ts-latt-bounded-score-point (:instance ts-latt-score-inputs-agree-p-necc (head h) (col j) (inner i)))
   :in-theory (union-theories '(ts-latt-point-p ts-adot-input-p ts-adot-bounded acl2::unsigned-byte-p-forward natp
        ts-latt-binary-query ts-latt-binary-cache) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-latt-all-score-operands-ready-through
 (implies (and (ts-latt-score-inputs-agree-p ell pos prior ram tape) (unsigned-byte-p 7 pos) (ts-latt-point-p h j i pos))
   (ts-adot-inputs-through h j i ell pos prior))
 :hints (("Goal" :induct (ts-adot-inputs-through h j i ell pos prior)
   :in-theory (union-theories '((:induction ts-adot-inputs-through)) (theory 'minimal-theory)))
  ("Subgoal *1/1" :use (ts-latt-score-point-ready)
   :expand ((ts-adot-inputs-through h j i ell pos prior))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/2" :use (ts-latt-score-point-ready (:instance ts-latt-previous-point (p pos)))
   :expand ((ts-adot-inputs-through h j i ell pos prior))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/3" :use (ts-latt-score-point-ready)
   :expand ((ts-adot-inputs-through h j i ell pos prior))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/4" :use (ts-latt-score-point-ready)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-latt-all-trained-score-operands-are-binary
 (implies (and (ts-latt-score-inputs-agree-p ell pos prior ram tape) (unsigned-byte-p 7 pos))
   (ts-adot-inputs-through 7 pos 7 ell pos prior))
 :hints (("Goal" :use ((:instance ts-latt-all-score-operands-ready-through (h 7) (j pos) (i 7)))
   :in-theory (union-theories '(ts-latt-point-p (:e unsigned-byte-p)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-latt-dot (n inner head col ell ram tape)
 (if (zp n) 0
  (+ (* (ts-latt-model-query head inner ram tape)
        (ts-latt-model-cache nil head col inner ell ram tape))
     (ts-latt-dot (1- n) (1+ inner) head col ell ram tape))))

(local (defun ts-latt-dot-scan-induct (n inner head col ell ram tape acc)
 (if (zp n) acc
  (ts-latt-dot-scan-induct (1- n) (1+ inner) head col ell ram tape
    (+ acc (* (ts-latt-model-query head inner ram tape)
              (ts-latt-model-cache nil head col inner ell ram tape)))))))
(local (defthmd ts-latt-reference-dot-and-an-initial-accumulator
 (implies (integerp acc)
  (equal (acl2::s14-dot-scan (acl2::s14-score-terms n inner head col ell ram (acl2::stories260k-fixed-rom) tape) acc)
         (+ acc (ts-latt-dot n inner head col ell ram tape))))
 :hints (("Goal" :induct (ts-latt-dot-scan-induct n inner head col ell ram tape acc)
   :in-theory (e/d (acl2::s14-score-terms acl2::s14-dot-scan acl2::s14-m1-op acl2::tp-value ts-latt-dot ts-latt-model-query
         ts-latt-model-cache ts-rmodel-read)
        (acl2::tp-read loghead logtail floor acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))))))

(local (defthmd ts-latt-dot-last-term
 (implies (and (natp n) (integerp inner))
   (equal (ts-latt-dot (1+ n) inner head col ell ram tape)
     (+ (ts-latt-dot n inner head col ell ram tape)
        (* (ts-latt-model-query head (+ n inner) ram tape)
           (ts-latt-model-cache nil head col (+ n inner) ell ram tape)))))
 :hints (("Goal" :induct (ts-latt-dot n inner head col ell ram tape)
   :in-theory (e/d (ts-latt-dot) (ts-latt-model-query ts-latt-model-cache)))
   ("Subgoal *1/1" :expand ((ts-latt-dot 1 inner head col ell ram tape))))))

(local (defthmd ts-latt-integer-previous
 (implies (and (natp n) (<= n 8) (posp n))
  (and (natp (1- n)) (<= (1- n) 8) (unsigned-byte-p 3 (1- n))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-latt-signed-reference-product
 (implies (and (integerp acc) (signed-byte-p 16 q) (signed-byte-p 16 key))
  (equal (ts-aframe-signed-update (loghead 40 acc) (loghead 40 q) (loghead 16 key))
     (loghead 40 (+ acc (* key q)))))
 :hints (("Goal" :use ((:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x acc) (acl2::y (* key q)))
                (:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x (loghead 40 acc)) (acl2::y (* key q))))
    :in-theory (e/d (ts-aframe-signed-update bitops::cancel-loghead-under-logext acl2::logext-identity) (loghead logext bitops::loghead-of-+-of-loghead-same))
    :do-not-induct t))))

(local (defthmd ts-latt-physical-dot-matches-reference-dot
 (implies (and (ts-latt-score-inputs-agree-p ell pos prior ram tape)
               (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos) (natp n) (<= n 8))
  (equal (ts-adot-fold n head col ell prior) (loghead 40 (ts-latt-dot n 0 head col ell ram tape))))
 :hints (("Goal" :induct (ts-latt-count n)
   :in-theory (union-theories '((:induction ts-latt-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-latt-integer-previous
       (:instance ts-latt-dot-last-term (n (1- n)) (inner 0))
       (:instance ts-latt-score-inputs-agree-p-necc (inner (1- n)))
       (:instance ts-latt-signed-reference-product
          (acc (ts-latt-dot (1- n) 0 head col ell ram tape))
          (q (ts-latt-model-query head (1- n) ram tape))
          (key (ts-latt-model-cache nil head col (1- n) ell ram tape))))
   :expand ((ts-adot-fold n head col ell prior))
   :in-theory (union-theories '(ts-latt-point-p natp posp zp acl2::fold-consts-in-+ acl2::commutativity-of-+ acl2::commutativity-of-* fix-of-number acl2::unicity-of-0 (:type-prescription ts-latt-dot) (:e binary-+) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-adot-fold 0 head col ell prior) (ts-latt-dot 0 0 head col ell ram tape))
   :in-theory (union-theories '(natp zp (:e zp) (:e loghead)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm ts-latt-index-bits
 (let ((h (loghead 3 h)) (j (loghead 7 j)))
  (and (unsigned-byte-p 10 (logapp 7 j h)) (equal (logtail 7 (logapp 7 j h)) h) (equal (loghead 7 (logapp 7 j h)) j)))
 :rule-classes nil))
(local (defthmd ts-latt-index
 (implies (and (unsigned-byte-p 3 h) (unsigned-byte-p 7 j))
  (and (unsigned-byte-p 10 (logapp 7 j h)) (equal (logtail 7 (logapp 7 j h)) h) (equal (loghead 7 (logapp 7 j h)) j)))
 :hints (("Goal" :use (ts-latt-index-bits)
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(defthmd ts-latt-the-fitted-score-matrix-matches-the-executable-dot-products
 (let* ((out (ts-mp-state-at (ts-awalk-span pos) pins prior)) (rom (acl2::stories260k-fixed-rom))
        (dot (acl2::s14-dot-scan (acl2::s14-score-terms 8 0 head col ell ram rom tape) 0)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior)
               (ts-latt-score-inputs-agree-p ell pos prior ram tape) (ts-latt-point-p head col 0 pos))
   (equal (ts-aframe-score head col out) (loghead 40 dot))))
 :hints (("Goal" :use (ts-latt-all-trained-score-operands-are-binary
    (:instance ts-latt-index (h head) (j col))
    (:instance ts-latt-physical-dot-matches-reference-dot (n 8))
    (:instance ts-latt-reference-dot-and-an-initial-accumulator (n 8) (inner 0) (acc 0))
    (:instance ts-adot-score-scaling-starts-with-all-eight-component-dot-products-and-all-other-rows-preserved
       (probe (logapp 7 col head))))
   :in-theory (union-theories '(ts-aslot-entry-p ts-rwalk-domain ts-latt-point-p ts-aframe-score acl2::unicity-of-0 fix-of-number (:type-prescription ts-latt-dot) (:e unsigned-byte-p) (:e natp)
       (:e member-equal) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-latt-head-initialization-range
 (implies (and (ts-rwalk-domain ell pos limit) (unsigned-byte-p 3 head))
  (and (natp (ts-awalk-span pos)) (unsigned-byte-p 4 head) (ts-ahinit-done bank (ts-awalk-span pos) head)))
 :hints (("Goal" :in-theory (enable ts-ahinit-done ts-ahinit-store ts-ahinit-start ts-rwalk-domain ts-awalk-span unsigned-byte-p integer-range-p)))))

(defthmd ts-latt-the-score-traversal-initializes-all-head-maxima-and-sums-in-every-layer
 (let ((out (ts-mp-state-at (ts-awalk-span pos) pins prior)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (unsigned-byte-p 3 head))
  (and (equal (ts-ahead-word :max 48 head out) (ts-ahinit-value :max))
       (equal (ts-ahead-word :sum 40 head out) 0)
       (ts-resreg-state-p (ts-awalk-point 44 0 0 0 0 ell pos limit) (nth (ts-awalk-span pos) pins) out))))
 :hints (("Goal" :use (
    (:instance ts-latt-head-initialization-range (bank :max))
    (:instance ts-latt-head-initialization-range (bank :sum))
    (:instance ts-ahinit-every-clock-of-the-score-traversal-preserves-each-maximum-or-sum-until-its-one-initializing-write
       (bank :max) (n (ts-awalk-span pos)) (probe head))
    (:instance ts-ahinit-every-clock-of-the-score-traversal-preserves-each-maximum-or-sum-until-its-one-initializing-write
       (bank :sum) (n (ts-awalk-span pos)) (probe head))
    ts-awalk-the-score-loop-runs-for-128-plus-576-clocks-per-tape-position)
   :in-theory (union-theories '(ts-aslot-entry-p (:e ts-ahead-width) (:e ts-ahinit-value) (:e member-equal) (:e <) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
