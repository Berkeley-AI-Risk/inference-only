; Relate the fitted program's remaining-clock measure to its current layer.
(in-package "SV")
(include-book "fitted-trained-sweep-arithmetic-source-contacts" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))

(defun ts-issue-local-program-budget (pc age i j k ell pos)
 (let* ((layout (acl2::m5d-layout pc))
        (plan (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))
        (dims (caar plan))
        (index (acl2::m5d-flat-index (nth 3 layout) (nth 2 layout) i j k (or (cadr dims) 1) (or (caddr dims) 1))))
   (acl2::m5d-clock-budget (list plan index age))))

(defun ts-issue-layer-start-budget (pos) (+ 531104 (* 2432 (nfix pos))))


(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))


(local (defthmd ts-issue-the-clock-budget-splits-at-a-plan-tail
 (implies (consp a)
  (equal (acl2::m5d-clock-budget (list (append a b) index age))
    (+ (acl2::m5d-clock-budget (list a index age)) (acl2::tp-plan-clocks b))))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-clock-budget acl2::m5d-plan-clocks-append binary-append
      acl2::associativity-of-+ acl2::commutativity-2-of-+ acl2::commutativity-of-+
      car-cons cdr-cons endp (:e consp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-issue-all-layer-budgets-add-to-the-remaining-plan
 (equal (acl2::tp-plan-clocks (acl2::tp-layers n pos)) (* (nfix n) (ts-issue-layer-start-budget pos)))
 :hints (("Goal" :induct (acl2::tp-layers n pos)
    :in-theory (enable acl2::tp-layers acl2::tp-plan-clocks ts-issue-layer-start-budget)))))

(local (defthmd ts-issue-the-region-plan-provides-the-local-and-remaining-budget
 (let* ((region (acl2::m5d-region-blocks pc ell pos)) (plan (acl2::m5d-local-blocks pc region))
       (s (list 1 0 pc age i j k ell pos limit)))
  (implies (consp plan)
   (equal (ts-deadline-budget s) (+ (ts-issue-local-program-budget pc age i j k ell pos)
                         (acl2::tp-plan-clocks (acl2::m5d-after-region pc ell pos limit))))))
 :hints (("Goal" :use (
    (:instance ts-issue-the-clock-budget-splits-at-a-plan-tail
       (a (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))
       (b (acl2::m5d-after-region pc ell pos limit))
       (index (acl2::m5d-flat-index
        (nth 3 (acl2::m5d-layout pc)) (nth 2 (acl2::m5d-layout pc)) i j k
        (or (cadr (car (acl2::m5d-source-block pc ell pos))) 1)
        (or (caddr (car (acl2::m5d-source-block pc ell pos))) 1)))))
   :in-theory (union-theories '(ts-deadline-budget acl2::m5d-logical-cursor ts-issue-local-program-budget
      acl2::m5d-remaining-plan acl2::m5d-source-block nth car-cons cdr-cons endp
       (:e zp) (:e binary-+) (:e endp) (:e consp) (:e car) (:e cdr) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-position-budget-is-its-clock-count-plus-the-future-plan
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit))
  (equal (ts-deadline-budget (ts-run-initial pos limit))
    (+ (ts-lpos-end-clock pos) (acl2::tp-plan-clocks (acl2::m5d-after-position pos limit)))))
 :hints (("Goal" :use ( (:instance ts-deadline-initial-budget (first pos))
      (:instance acl2::m5d-exact-clock-count-for-any-cached-start (acl2::pos (1+ pos)) (acl2::count (- limit pos)))
      (:instance acl2::m5d-head-clock-count (acl2::pos pos)))
   :cases ((equal pos limit))
   :in-theory (union-theories '(acl2::m5d-after-position ts-lpos-one-position-clock-is-linear-in-causal-length
       unsigned-byte-p integer-range-p natp posp (:e expt) (:e equal) (:e binary-+))
       (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-budget-difference-for-an-in-layer-site-is-its-position-relative-clock
 (let* ((s (list 1 0 pc age i j k ell pos limit))
        (local (ts-issue-local-program-budget pc age i j k ell pos)))
   (implies (and (natp ell) (< ell 5) (natp pc) (<= 2 pc) (< pc 90)
           (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
           (consp (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos))))
     (equal (- (ts-deadline-budget (ts-run-initial pos limit)) (ts-deadline-budget s))
        (+ 520 (* ell (ts-lfront-layer-clock pos)) (- (ts-issue-layer-start-budget pos) local)))))
 :hints (("Goal" :use (ts-issue-the-region-plan-provides-the-local-and-remaining-budget
      ts-issue-the-position-budget-is-its-clock-count-plus-the-future-plan
      (:instance ts-issue-all-layer-budgets-add-to-the-remaining-plan (n (- 4 ell))))
  :in-theory (union-theories '(acl2::m5d-after-region acl2::m5d-plan-clocks-append ts-issue-layer-start-budget
       ts-lpos-one-position-clock-is-linear-in-causal-length ts-lfront-layer-clock ts-lfront-output-clock
       ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
       unsigned-byte-p integer-range-p natp nfix (:e expt) (:e equal) (:e binary-+)) (theory 'minimal-theory))
  :nonlinearp t :do-not '(preprocess) :do-not-induct t)))
