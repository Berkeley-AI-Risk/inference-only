(in-package "ACL2")
(include-book "reference-sampled-core-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-clear-pin-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-full-greedy-head-has-eight-blocks
  (equal (len (tp-head pos)) 8)
  :hints (("Goal"
           :in-theory (enable tp-head tp-rms tp-block len)))))

(local (defthmd s03-any-complete-reference-suffix-includes-its-eight-head-blocks
  (<= 8 (len (tp-plan start count)))
  :hints (("Goal" :induct (tp-plan start count)
           :in-theory (e/d (s03-the-full-greedy-head-has-eight-blocks) (tp-head tp-position))))))

(local (defthmd s03-every-earlier-region-retains-at-least-the-full-head
  (implies (< pc 90) (<= 8 (len (m5d-after-region pc ell pos limit))))
  :hints (("Goal"
           :use ((:instance s03-any-complete-reference-suffix-includes-its-eight-head-blocks
                            (start (1+ pos)) (count (- limit pos))))
           :in-theory (e/d (m5d-after-region m5d-after-position s03-the-full-greedy-head-has-eight-blocks)
                           (tp-plan tp-layers tp-head)) :do-not-induct t))))

(local (defund s03-normalization-instruction-offset-is-checked-p (pc)
  (and (natp (car (m5d-layout pc))) (< (car (m5d-layout pc)) 4))))

(local (defun s03-normalization-instruction-offsets-checked-p (count)
  (if (zp count) t
    (and (s03-normalization-instruction-offset-is-checked-p (+ 90 (1- count)))
         (s03-normalization-instruction-offsets-checked-p (1- count))))))

(local (defthmd s03-the-normalization-instruction-offset-table-check-passes
  (s03-normalization-instruction-offsets-checked-p 8)
  :hints (("Goal" :in-theory (union-theories '((:e s03-normalization-instruction-offsets-checked-p))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-the-normalization-instruction-offset-table-check-covers-its-range
  (implies (and (natp offset) (< offset (nfix count))
                (s03-normalization-instruction-offsets-checked-p count))
    (s03-normalization-instruction-offset-is-checked-p (+ 90 offset)))
  :hints (("Goal"
           :induct (s03-normalization-instruction-offsets-checked-p count)
           :in-theory (disable m5d-layout))
          ("Subgoal *1/2" :cases ((equal offset (1- count)))))))

(defthmd s03-the-normalization-instruction-block-offset-is-below-four
  (implies (and (natp pc) (<= 90 pc) (< pc 98))
    (and (natp (car (m5d-layout pc))) (< (car (m5d-layout pc)) 4)))
  :hints (("Goal"
           :use (s03-the-normalization-instruction-offset-table-check-passes
                 (:instance s03-the-normalization-instruction-offset-table-check-covers-its-range
                            (offset (- pc 90)) (count 8)))
           :in-theory (e/d (s03-normalization-instruction-offset-is-checked-p)
                           (m5d-layout s03-normalization-instruction-offsets-checked-p))
           :do-not-induct t)))

(defthmd s03-before-the-logit-clear-pass-the-reference-greedy-schedule-has-at-least-five-blocks
  (implies (and (natp pc) (< pc 98)) (< 4 (len (m5d-remaining-plan pc ell pos limit))))
  :hints (("Goal"
           :cases ((< pc 90))
           :use (s03-every-earlier-region-retains-at-least-the-full-head
                 s03-the-normalization-instruction-block-offset-is-below-four
                 s03-the-full-greedy-head-has-eight-blocks)
           :in-theory (e/d (m5d-remaining-plan m5d-after-region
                            m5d-local-blocks m5d-region-blocks m5d-source-region
                            len-of-append len-of-nthcdr)
                           (tp-head tp-layer tp-layers m5d-prefix-blocks m5d-after-position
                            m5d-layout nthcdr))
           :do-not-induct t)))

(defthmd stories260k-fit03-the-shared-cursor-before-logit-clear-keeps-the-sampled-plan-active
  (let ((cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (natp pc) (< pc 98)
                  (s03-reference-core-matches-p sampled greedy tail)
                  (equal (len tail) 2)
                  (equal (m5d-reference-cursor greedy) (m5d-logical-cursor cursor)))
      (consp (tp-get :plan sampled))))
  :hints (("Goal"
           :use s03-before-the-logit-clear-pass-the-reference-greedy-schedule-has-at-least-five-blocks
           :in-theory (union-theories '(s03-reference-core-matches-p m5d-reference-cursor m5d-logical-cursor
                                        len-of-append len car-cons cdr-cons cons-equal
                                        nth (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-greedy-cursor-at-the-first-normalization-clock-has-the-full-head
  (equal (m5d-logical-cursor (list 1 0 90 0 0 0 0 0 pos pos))
         (list (tp-head pos) 0 0))
  :hints (("Goal"
           :in-theory (e/d (m5d-logical-cursor m5d-flat-index m5d-remaining-plan
                            m5d-after-region m5d-local-blocks m5d-region-blocks
                            m5d-source-region m5d-source-block m5d-within-block m5d-body-width)
                           (tp-head tp-layer m5d-prefix-blocks))
           :do-not-induct t))))

(local (defthmd s03-the-first-six-greedy-head-blocks-are-the-normalization-and-sampled-logit-plan
  (equal (take 6 (tp-head pos))
         (append (tp-rms :final :x 64 0 pos)
                 (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos))))
  :hints (("Goal"
           :in-theory (enable tp-head tp-rms tp-block take nth
                              s03-reference-head-clear-block s03-reference-head-logit-block)
           :do-not-induct t))))

(local (defthm s03-two-trailing-blocks-of-the-greedy-head-leave-exactly-its-first-six
  (implies (and (true-listp plan)
                (equal (append plan tail) (tp-head pos)) (equal (len tail) 2))
    (equal plan (take 6 (tp-head pos))))
  :hints (("Goal"
           :use (s03-the-full-greedy-head-has-eight-blocks
                 (:instance take-of-append (n 6) (x plan) (y tail))
                 (:instance len-of-append (x plan) (y tail)))
           :in-theory (e/d (take-of-len-free) (take-of-append len-of-append tp-head))
           :do-not-induct t))
  :rule-classes nil))

(defthmd stories260k-fit03-the-first-sampled-normalization-clock-starts-the-final-rms-then-clear-and-mac-plan
  (implies (and (s03-reference-core-matches-p sampled greedy tail)
                (true-listp (tp-get :plan sampled)) (equal (len tail) 2)
                (equal (m5d-reference-cursor greedy)
                       (m5d-logical-cursor (list 1 0 90 0 0 0 0 0 pos pos))))
    (and (equal (tp-get :index sampled) 0) (equal (tp-get :age sampled) 0)
         (equal (tp-get :plan sampled)
                (append (tp-rms :final :x 64 0 pos)
                        (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos))))))
  :hints (("Goal"
           :use (s03-the-greedy-cursor-at-the-first-normalization-clock-has-the-full-head
                 s03-the-first-six-greedy-head-blocks-are-the-normalization-and-sampled-logit-plan
                 (:instance s03-two-trailing-blocks-of-the-greedy-head-leave-exactly-its-first-six
                            (plan (tp-get :plan sampled))))
           :in-theory (union-theories '(s03-reference-core-matches-p s03-reference-core-data m5d-reference-cursor
                                        car-cons cdr-cons cons-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
