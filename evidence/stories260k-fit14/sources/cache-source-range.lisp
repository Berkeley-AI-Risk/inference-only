(in-package "ACL2")
(include-book "logical-bank-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "rope-layer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (defthmd s14-nonnegative-index-is-even-or-odd-coordinate
 (implies (natp i)
   (let ((r (floor i 2))) (and (natp r) (or (equal i (* 2 r)) (equal i (+ 1 (* 2 r)))))))
 :hints (("Goal" :use ((:instance floor-bounded-by-/ (x i) (y 2)))
     :in-theory (disable floor mod) :do-not-induct t))))
(local (defthmd s14-one-rope-block-is-its-plan
 (let* ((p (tp-rope src pairs ell pos)) (b (car p)))
  (equal (tp-run-plan p ram rom tape) (tp-run-block (tp-count b) b ram rom tape)))
 :hints (("Goal" :in-theory (e/d (tp-rope tp-block tp-run-plan) (tp-run-block tp-count s14-reference-span-is-the-m1-block-suffix))))))
(defthmd s14-rotary-plan-delivers-every-single-a16-coordinate
 (implies (and (natp i) (natp pairs) (< i (* 2 pairs)) (natp pos) (not (member-eq src '(:rom :tape))))
   (signed-byte-p 16 (tp-read (list src i) (tp-run-plan (tp-rope src pairs ell pos) ram rom tape) rom tape)))
 :hints (("Goal" :use (s14-one-rope-block-is-its-plan s14-nonnegative-index-is-even-or-odd-coordinate
                       (:instance s14-real-rope-block-produces-a16-pairs-for-both-query-and-key (r (floor i 2))))
        :in-theory (disable floor mod tp-run-plan tp-run-block tp-count tp-read tp-rope signed-byte-p s14-rotary-source-pair
                            s14-reference-span-is-the-m1-block-suffix)
        :do-not-induct t)))
(defthmd s14-real-layer-prefix-through-v-projection-and-both-rotations
 (equal (take 15 (tp-layer ell pos))
         (append (take 10 (tp-layer ell pos)) (tp-project :wv :n :v 32 64 512 ell pos)
                 (tp-rope :q 32 ell pos) (tp-rope :k 16 ell pos)))
 :hints (("Goal" :in-theory (enable tp-layer tp-rms tp-project tp-rope tp-attend tp-block) :do-not-induct t)))
(defun s14-layer-after-v (ell pos ram rom tape)
 (tp-run-plan (tp-project :wv :n :v 32 64 512 ell pos) (tp-run-plan (take 10 (tp-layer ell pos)) ram rom tape) rom tape))
(defun s14-layer-after-q-rope (ell pos ram rom tape)
 (tp-run-plan (tp-rope :q 32 ell pos) (s14-layer-after-v ell pos ram rom tape) rom tape))
(defun s14-layer-before-kv (ell pos ram rom tape) (tp-run-plan (take 15 (tp-layer ell pos)) ram rom tape))
(defthmd s14-layer-before-cache-is-its-last-rotation
 (equal (s14-layer-before-kv ell pos ram rom tape)
        (tp-run-plan (tp-rope :k 16 ell pos) (s14-layer-after-q-rope ell pos ram rom tape) rom tape))
 :hints (("Goal" :in-theory (e/d (s14-layer-before-kv s14-layer-after-v s14-layer-after-q-rope
                 s14-real-layer-prefix-through-v-projection-and-both-rotations s14-splitting-a-reference-plan-preserves-execution)
              (tp-layer tp-rms tp-project tp-rope tp-run-plan append)) :do-not-induct t)))
(defthm s14-rotations-do-not-modify-v-and-k-rotation-keeps-q
 (and (s14-plan-does-not-write-bank (tp-rope :q 32 ell pos) :v)
      (s14-plan-does-not-write-bank (tp-rope :k 16 ell pos) :v)
      (s14-plan-does-not-write-bank (tp-rope :k 16 ell pos) :q))
 :hints (("Goal" :in-theory (enable tp-rope tp-block s14-plan-does-not-write-bank s14-body-does-not-write-bank))))
(defthm s14-all-query-and-cache-source-ports-are-a16-after-the-real-layer-prefix
 (implies (and (natp i) (natp ell) (natp pos))
   (let ((ready (s14-layer-before-kv ell pos ram rom tape)))
     (and (implies (< i 64) (signed-byte-p 16 (tp-read (list :q i) ready rom tape)))
          (implies (< i 32) (and (signed-byte-p 16 (tp-read (list :k i) ready rom tape))
                                  (signed-byte-p 16 (tp-read (list :v i) ready rom tape)))))))
 :hints (("Goal" :use (s14-layer-before-cache-is-its-last-rotation
      (:instance s14-rotary-plan-delivers-every-single-a16-coordinate (src :k) (pairs 16)
                                (ram (s14-layer-after-q-rope ell pos ram rom tape)))
      (:instance s14-rotary-plan-delivers-every-single-a16-coordinate (src :q) (pairs 32)
                                (ram (s14-layer-after-v ell pos ram rom tape)))
      (:instance s14-complete-real-m1-projection-produces-saturated-dot (q i) (w :wv) (src :n) (dst :v)
                       (rows 32) (cols 64) (div 512) (ram (tp-run-plan (take 10 (tp-layer ell pos)) ram rom tape))))
   :in-theory (e/d (s14-layer-after-q-rope s14-layer-after-v s14-any-unwritten-array-survives-a-real-m1-plan)
                  (s14-layer-before-kv tp-read tp-rope tp-run-plan tp-project tp-layer signed-byte-p
                   s14-plan-does-not-write-bank s14-rotary-source-pair s14-dot-scan s14-project-terms s14-saturated-ratio))
   :do-not-induct t))
 :rule-classes nil)
