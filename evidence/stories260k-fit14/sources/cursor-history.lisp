(in-package "SV")
(include-book "cursor-refinement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-frontier" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cursor-positive" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun m5d-canonical-running (s) (list 1 0 (nth 2 s) (nth 3 s) (nth 4 s) (nth 5 s) (nth 6 s) (nth 7 s) (nth 8 s) (nth 9 s)))
(defun m5d-active-state-p (s) (and (equal s (m5d-canonical-running s)) (s14-progress-domain s)))
(defun m5d-clean-observations (o) (and (equal (nth 5 o) 0) (equal (nth 6 o) 0)))
(defun m5d-remaining-hardware-clocks (s) (acl2::m5d-clock-budget (acl2::m5d-logical-cursor s)))
(local (in-theory (disable acl2::m5d-clock-budget acl2::m5d-logical-cursor s14-progress-row s14-progress-domain
 acl2::m5d-pc-class acl2::m5d-pc-target acl2::m5d-next-block-site s14-progress-decode
 m5d-clock-signals-p acl2::m5d-live-coordinate-p acl2::m5d-ordinal-at-clock acl2::m5d-next-program-cursor m5d-active-state-p m5d-canonical-running s14-b s14-progress-preserved m5d-remaining-hardware-clocks)))
(local (defthm m5d-inactive-clock-is-zero
 (implies (equal (car s) 0) (equal (m5d-remaining-hardware-clocks s) 0))
 :hints (("Goal" :in-theory (enable m5d-remaining-hardware-clocks acl2::m5d-clock-budget acl2::m5d-logical-cursor)))))
(local (defthm m5d-target-reconstructs-running
 (let ((new (acl2::m5d-pc-target pc age i j k ell pos limit)))
  (if (equal (car new) 0) t (equal (m5d-canonical-running new) new)))
 :hints (("Goal" :in-theory (enable acl2::m5d-pc-target m5d-canonical-running acl2::m5d-next-block-site))) :rule-classes nil))
(local (defthm m5d-physical-preserved
 (implies (and (s14-progress-domain (list 1 0 pc age i j k ell pos limit)) (unsigned-byte-p 9 status))
      (s14-progress-preserved (list 1 0 pc age i j k ell pos limit) status))
 :hints (("Goal" :use (s14-no-stall-on-a-nonfaulting-running-clock)
    :in-theory (e/d (s14-progress-domain) (s14-progress-decode)))) :rule-classes nil))
(local (defthm m5d-positive-at-running-state
 (implies (m5d-active-state-p s) (posp (m5d-remaining-hardware-clocks s)))
 :hints (("Goal" :use ((:instance m5d-running-hardware-has-the-source-coordinate (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
        (:instance acl2::m5d-running-hardware-coordinate-has-positive-budget (acl2::pc (nth 2 s)) (acl2::age (nth 3 s)) (acl2::i (nth 4 s)) (acl2::j (nth 5 s)) (acl2::k (nth 6 s)) (acl2::ell (nth 7 s)) (acl2::pos (nth 8 s)) (acl2::limit (nth 9 s))))
       :in-theory (enable m5d-active-state-p m5d-canonical-running m5d-remaining-hardware-clocks)
       :do-not-induct t)) :rule-classes nil))
(local (defthm m5d-next-domain-on-no-done
 (let* ((s (list 1 0 pc age i j k ell pos limit)) (row (s14-progress-row s status)) (o (car row)) (new (cadr row)))
  (implies (and (s14-progress-domain s) (unsigned-byte-p 9 status) (m5d-clean-observations o) (not (equal (nth 4 o) 1)))
           (s14-progress-domain new)))
 :hints (("Goal" :use (m5d-physical-preserved) :in-theory (union-theories '(s14-progress-preserved m5d-clean-observations acl2::car-cons acl2::cdr-cons) (theory 'minimal-theory)))) :rule-classes nil))
(local (defthm m5d-b-bit-iff
 (equal (equal (s14-b x) 1) (if x t nil)) :hints (("Goal" :in-theory (enable s14-b)))))
(local (defthm m5d-step-with-explicit-coordinates
 (let* ((s (list 1 0 pc age i j k ell pos limit)) (row (s14-progress-row s status)) (o (car row)) (new (cadr row))
        (store (and (equal (nth 3 s) 7) (or (equal (nth 2 s) 38) (equal (nth 2 s) 39)))))
  (implies (and (s14-progress-domain s) (unsigned-byte-p 9 status) (m5d-clean-observations o))
    (and (equal (m5d-remaining-hardware-clocks new) (1- (m5d-remaining-hardware-clocks s)))
         (equal (acl2::m5d-logical-cursor new) (acl2::m5d-next-program-cursor (acl2::m5d-logical-cursor s)))
         (equal (acl2::m5d-ordinal-at-clock new) (+ (acl2::m5d-ordinal-at-clock s) (if store 1 0)))
         (if (equal (nth 4 o) 1) (equal (car new) 0) (m5d-active-state-p new)))))
 :hints (("Goal" :use (m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline
    m5d-next-domain-on-no-done m5d-target-reconstructs-running m5d-running-hardware-has-the-source-coordinate
    (:instance acl2::m5d-cache-cursor-extends-on-precisely-the-store-retirement (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
 :in-theory (union-theories '(m5d-clean-observations m5d-active-state-p m5d-remaining-hardware-clocks m5d-b-bit-iff acl2::car-cons acl2::cdr-cons
  (:e nth) (:definition nth) (:e zp) (:e binary-+) (:e not) (:e equal) (:e consp) (:e cdr) (:e car)) (theory 'minimal-theory))
 :do-not-induct t)) :rule-classes nil))
(defthm m5d-active-physical-clock-and-cache-frontier
 (let* ((row (s14-progress-row s status)) (o (car row)) (new (cadr row))
        (store (and (equal (nth 3 s) 7) (or (equal (nth 2 s) 38) (equal (nth 2 s) 39)))))
  (implies (and (m5d-active-state-p s) (unsigned-byte-p 9 status) (m5d-clean-observations o))
    (and (equal (m5d-remaining-hardware-clocks new) (1- (m5d-remaining-hardware-clocks s)))
         (equal (acl2::m5d-logical-cursor new) (acl2::m5d-next-program-cursor (acl2::m5d-logical-cursor s)))
         (equal (acl2::m5d-ordinal-at-clock new) (+ (acl2::m5d-ordinal-at-clock s) (if store 1 0)))
         (if (equal (nth 4 o) 1) (equal (car new) 0) (m5d-active-state-p new)))))
 :hints (("Goal" :use ((:instance m5d-step-with-explicit-coordinates (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
 :in-theory (union-theories '(m5d-active-state-p m5d-canonical-running) (theory 'minimal-theory)))) :rule-classes nil)
(defun m5d-clean-compute-history (s statuses)
 (declare (xargs :measure (len statuses)))
 (if (endp statuses) t
  (let* ((status (car statuses)) (row (s14-progress-row s status)) (o (car row)))
   (and (unsigned-byte-p 9 status) (m5d-clean-observations o)
        (or (equal (nth 4 o) 1) (m5d-clean-compute-history (cadr row) (cdr statuses)))))))
(defun m5d-first-fitted-completion (s statuses)
 (declare (xargs :measure (len statuses)))
 (if (endp statuses) 0
  (let* ((row (s14-progress-row s (car statuses))) (o (car row)))
    (if (equal (nth 4 o) 1) 1
      (let ((later (m5d-first-fitted-completion (cadr row) (cdr statuses)))) (if (zp later) 0 (1+ later)))))))
(local (defthm m5d-count-on-one-clock
 (let* ((row (s14-progress-row s status)) (o (car row)) (new (cadr row)))
  (implies (and (m5d-active-state-p s) (unsigned-byte-p 9 status) (m5d-clean-observations o))
    (if (equal (nth 4 o) 1) (equal (m5d-remaining-hardware-clocks s) 1)
      (and (m5d-active-state-p new) (equal (m5d-remaining-hardware-clocks new) (1- (m5d-remaining-hardware-clocks s)))))))
 :hints (("Goal" :use (m5d-active-physical-clock-and-cache-frontier (:instance m5d-inactive-clock-is-zero (s (cadr (s14-progress-row s status)))))
   :in-theory (disable m5d-clean-observations m5d-inactive-clock-is-zero unsigned-byte-p acl2::m5d-ordinal-at-clock acl2::m5d-next-program-cursor nth))) :rule-classes nil))
(defthm m5d-first-fitted-completion-after-exact-remaining-clocks
 (implies (and (m5d-active-state-p s) (m5d-clean-compute-history s statuses))
  (equal (m5d-first-fitted-completion s statuses)
         (if (<= (m5d-remaining-hardware-clocks s) (len statuses)) (m5d-remaining-hardware-clocks s) 0)))
 :hints (("Goal" :induct (m5d-first-fitted-completion s statuses)
 :in-theory (disable unsigned-byte-p m5d-clean-observations m5d-remaining-hardware-clocks m5d-active-state-p acl2::m5d-ordinal-at-clock acl2::m5d-next-program-cursor nth))
  ("Subgoal *1/4" :use (m5d-positive-at-running-state (:instance m5d-positive-at-running-state (s (cadr (s14-progress-row s (car statuses))))) (:instance m5d-count-on-one-clock (status (car statuses)))))
  ("Subgoal *1/3" :use (m5d-positive-at-running-state (:instance m5d-positive-at-running-state (s (cadr (s14-progress-row s (car statuses))))) (:instance m5d-count-on-one-clock (status (car statuses)))))
  ("Subgoal *1/2" :use (m5d-positive-at-running-state (:instance m5d-positive-at-running-state (s (cadr (s14-progress-row s (car statuses))))) (:instance m5d-count-on-one-clock (status (car statuses)))))
  ("Subgoal *1/1" :use (m5d-positive-at-running-state (:instance m5d-positive-at-running-state (s (cadr (s14-progress-row s (car statuses))))) (:instance m5d-count-on-one-clock (status (car statuses))))))
 :rule-classes nil)
(defthm m5d-accepted-cached-range-first-fitted-done-clock
 (let* ((s (list 1 0 0 0 0 0 0 0 first limit)) (n (1+ (- limit first)))
        (budget (+ 284832 (* 2656040 n) (* 12160 first n) (* 6080 n (1- n)))))
  (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 limit) (<= first limit) (m5d-clean-compute-history s statuses))
   (equal (m5d-first-fitted-completion s statuses) (if (<= budget (len statuses)) budget 0))))
 :hints (("Goal" :use (s14-accepted-range-enters-progress-domain
   (:instance m5d-first-fitted-completion-after-exact-remaining-clocks (s (list 1 0 0 0 0 0 0 0 first limit)))
   (:instance acl2::m5d-entry-is-precisely-the-requested-tp-plan (acl2::pos first) (acl2::limit limit))
   (:instance acl2::m5d-exact-clock-count-for-any-cached-start (acl2::pos first) (acl2::count (1+ (- limit first)))))
 :in-theory (e/d (m5d-active-state-p m5d-canonical-running m5d-remaining-hardware-clocks)
    (acl2::tp-plan acl2::tp-plan-clocks m5d-first-fitted-completion m5d-clean-compute-history s14-clock-rank))
 :do-not-induct t)) :rule-classes nil)







