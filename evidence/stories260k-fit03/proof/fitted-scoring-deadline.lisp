; Exact first vocabulary-MAC clock of an uninterrupted sampled STEP.
(in-package "SV")
(include-book "fitted-step-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(include-book "cursor-positive" :dir :fit14-accepted :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defun ts-deadline-budget (s) (acl2::m5d-clock-budget (acl2::m5d-logical-cursor s)))
(defthmd ts-deadline-a-running-program-has-a-positive-budget
 (implies (ts-body-canonical-active-p s) (posp (ts-deadline-budget s)))
 :hints (("Goal" :use (
 (:instance m5d-running-hardware-has-the-source-coordinate
 (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
 (:instance acl2::m5d-running-hardware-coordinate-has-positive-budget
 (acl2::pc (nth 2 s)) (acl2::age (nth 3 s)) (acl2::i (nth 4 s)) (acl2::j (nth 5 s)) (acl2::k (nth 6 s)) (acl2::ell (nth 7 s)) (acl2::pos (nth 8 s)) (acl2::limit (nth 9 s))))
 :in-theory (union-theories '(ts-body-canonical-active-p ts-deadline-budget) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-deadline-a-clock-consumes-one-unit
 (implies (ts-body-canonical-active-p s)
          (equal (ts-deadline-budget (ts-body-next-coordinate s)) (1- (ts-deadline-budget s))))
 :hints (("Goal" :use (ts-body-reference-advances-the-program-and-budget)
   :in-theory (union-theories '(ts-deadline-budget) (theory 'minimal-theory)) :do-not-induct t)))
(defun ts-deadline-head-state (limit) (list 1 0 99 0 0 0 0 0 limit limit))
(fgl::def-fgl-thm ts-deadline-the-model-can-only-leave-the-prefix-at-the-first-head-coordinate
 (let* ((pc (loghead 8 pc)) (age (loghead 7 age)) (i (loghead 9 i)) (j (loghead 8 j)) (k (loghead 3 k))
        (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit))
        (s (list 1 0 pc age i j k ell pos limit))
        (next (cadr (s14-progress-row s *m5d-vg-healthy-status*))))
  (implies (and (< pc 99) (s14-progress-domain s))
     (and (equal (nth 9 next) limit)
          (or (< (nth 2 next) 99) (equal next (ts-deadline-head-state limit))))))
 :rule-classes nil)
(defthmd ts-deadline-no-program-step-can-skip-vocabulary-entry
 (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
   (let ((next (ts-body-next-coordinate s)))
    (and (equal (nth 9 next) (nth 9 s))
         (or (< (nth 2 next) 99) (equal next (ts-deadline-head-state (nth 9 s)))))))
 :hints (("Goal" :use (ts-body-reference-advances-the-program-and-budget
       (:instance ts-run-source-domain-implies-the-physical-counter-widths
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
       (:instance ts-deadline-the-model-can-only-leave-the-prefix-at-the-first-head-coordinate
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
   :expand ((ts-body-canonical-active-p s))
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(defun ts-deadline-count (s)
  (declare (xargs :measure (nfix (ts-deadline-budget s))
           :hints (("Goal" :use (ts-deadline-a-running-program-has-a-positive-budget ts-deadline-a-clock-consumes-one-unit)
                :in-theory (union-theories '(nfix posp o< o-p o-finp natp (:e o-p)) (theory 'minimal-theory)) :do-not-induct t))))
  (if (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
      (1+ (ts-deadline-count (ts-body-next-coordinate s))) 0))
(defthmd ts-deadline-head-pc (equal (nth 2 (ts-deadline-head-state limit)) 99)
  :hints (("Goal" :in-theory (union-theories '(ts-deadline-head-state nth car-cons cdr-cons (:e zp) (:e binary-+)) (theory 'minimal-theory)))))
(defthmd ts-deadline-count-at-head
 (equal (ts-deadline-count (ts-deadline-head-state limit)) 0)
 :hints (("Goal" :expand ((ts-deadline-count (ts-deadline-head-state limit)))
    :in-theory (union-theories '(ts-deadline-head-pc car-cons cdr-cons (:e zp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-deadline-count-is-the-difference-of-reference-budgets
 (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
    (equal (ts-deadline-count s)
           (- (ts-deadline-budget s) (ts-deadline-budget (ts-deadline-head-state (nth 9 s))))))
 :hints (("Goal" :induct (ts-deadline-count s)
    :in-theory (union-theories '((:induction ts-deadline-count) ts-deadline-count-at-head
       ts-run-domain-preserved-by-the-program ts-deadline-a-clock-consumes-one-unit) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-deadline-no-program-step-can-skip-vocabulary-entry ts-run-domain-preserved-by-the-program)
    :expand ((ts-deadline-count s))
    :in-theory (union-theories '(ts-deadline-count-at-head ts-deadline-a-clock-consumes-one-unit) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use (ts-deadline-no-program-step-can-skip-vocabulary-entry ts-run-domain-preserved-by-the-program)
    :expand ((ts-deadline-count s))
    :in-theory (union-theories '(ts-deadline-count-at-head ts-deadline-a-clock-consumes-one-unit) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defun ts-deadline-induct (s pins)
 (declare (xargs :measure (len pins)))
 (if (endp pins) s (ts-deadline-induct (ts-body-next-coordinate s) (cdr pins))))
(defthmd ts-deadline-positive-count-implies-a-pre-head-coordinate
  (implies (< 0 (ts-deadline-count s)) (and (ts-body-canonical-active-p s) (< (nth 2 s) 99)))
  :hints (("Goal" :expand ((ts-deadline-count s)) :in-theory (union-theories '((:e <)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-deadline-a-prefix-within-the-count-stays-in-the-body
 (implies (<= (len pins) (ts-deadline-count s)) (ts-run-before-head-p s pins))
 :hints (("Goal" :induct (ts-deadline-induct s pins)
    :in-theory (union-theories '((:induction ts-deadline-induct) ts-run-before-head-p len endp
        (:e len) car-cons cdr-cons (:type-prescription len) (:type-prescription ts-deadline-count)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-deadline-positive-count-implies-a-pre-head-coordinate)
      :expand ((ts-deadline-count s)) :do-not '(preprocess) :do-not-induct t)))


(defun ts-deadline-model-end (s pins)
 (declare (xargs :measure (len pins)))
 (if (endp pins) s (ts-deadline-model-end (ts-body-next-coordinate s) (cdr pins))))
(defthmd ts-deadline-program-is-at-head-after-exactly-its-count
 (implies (and (ts-body-canonical-active-p s)
               (or (< (nth 2 s) 99) (equal s (ts-deadline-head-state (nth 9 s))))
               (equal (len pins) (ts-deadline-count s)))
          (equal (ts-deadline-model-end s pins) (ts-deadline-head-state (nth 9 s))))
 :hints (("Goal" :induct (ts-deadline-induct s pins)
    :in-theory (union-theories '((:induction ts-deadline-induct) ts-deadline-model-end ts-deadline-count-at-head
       ts-deadline-head-pc len endp (:e <) (:e len) (:type-prescription len) (:type-prescription ts-deadline-count)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-deadline-no-program-step-can-skip-vocabulary-entry ts-run-domain-preserved-by-the-program)
     :expand ((ts-deadline-count s))
     :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-deadline-count s)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-deadline-state-after (pins prior)
  (if (endp pins) prior (ts-deadline-state-after (cdr pins) (ts-row-state-after prior (car pins)))))
(local (defthmd ts-deadline-empty-pins
  (implies (not (consp pins)) (and (equal (car pins) nil) (equal (cdr pins) nil)))
  :hints (("Goal" :in-theory (enable car cdr)))))
(local (defthmd ts-deadline-both-traces-contain-their-initial-state
  (and (consp (ts-body-physical-coordinates pins prior)) (consp (ts-body-program-coordinates s pins)))
  :hints (("Goal" :expand ((ts-body-physical-coordinates pins prior) (ts-body-program-coordinates s pins))
     :in-theory (theory 'minimal-theory) :do-not-induct t))))
(defthmd ts-deadline-final-physical-coordinate
 (equal (car (last (ts-body-physical-coordinates pins prior))) (ts-body-current nil (ts-deadline-state-after pins prior)))
 :hints (("Goal" :induct (ts-body-physical-coordinates pins prior)
   :in-theory (union-theories '(ts-body-physical-coordinates ts-deadline-state-after ts-body-current endp last
             ts-deadline-both-traces-contain-their-initial-state ts-deadline-empty-pins car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e last)) (theory 'minimal-theory)))))
(defthmd ts-deadline-final-program-coordinate
 (equal (car (last (ts-body-program-coordinates s pins))) (ts-deadline-model-end s pins))
 :hints (("Goal" :induct (ts-deadline-induct s pins)
   :in-theory (union-theories '((:induction ts-deadline-induct) ts-body-program-coordinates ts-deadline-model-end endp last
             ts-deadline-both-traces-contain-their-initial-state ts-deadline-empty-pins car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e last)) (theory 'minimal-theory)))))
(defthmd ts-deadline-scoring-starts-at-the-closed-form-model-clock
 (let* ((limit (loghead 7 (1- (nth 5 regs)))) (s (ts-run-initial cached limit))
        (after (ts-row-state-after prior (list rst rx)))
        (deadline (- (ts-deadline-budget s) (ts-deadline-budget (ts-deadline-head-state limit)))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached limit)
                (equal (len pins) deadline) (ts-run-contacts-p pins after))
     (equal (ts-body-current nil (ts-deadline-state-after pins after)) (ts-deadline-head-state limit))))
 :hints (("Goal" :use (ts-run-accepted-step-follows-the-reference-up-to-scoring
       (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (loghead 7 (1- (nth 5 regs)))))
       (:instance ts-deadline-count-is-the-difference-of-reference-budgets (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))))
       (:instance ts-deadline-a-prefix-within-the-count-stays-in-the-body (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))))
       (:instance ts-deadline-program-is-at-head-after-exactly-its-count (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))))
       (:instance ts-deadline-final-physical-coordinate (prior (ts-row-state-after prior (list rst rx))))
       (:instance ts-deadline-final-program-coordinate (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))))))
    :in-theory (union-theories '(ts-run-initial ts-run-accepted-step-p ts-launch-agreement bitops::unsigned-byte-p-of-loghead
        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e integerp) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


(defun ts-deadline-from-range (first limit)
 (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget (ts-deadline-head-state limit))))


(fgl::def-fgl-thm ts-deadline-greedy-work-remaining-at-scoring
 (equal (ts-deadline-budget (ts-deadline-head-state (loghead 7 limit))) 270352)
 :rule-classes nil)
(defthmd ts-deadline-initial-budget
 (let ((n (1+ (- limit first))))
  (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 limit) (<= first limit))
     (equal (ts-deadline-budget (ts-run-initial first limit))
            (+ 284832 (* 2656040 n) (* 12160 first n) (* 6080 n (1- n))))))
 :hints (("Goal" :use (
    (:instance acl2::m5d-entry-is-precisely-the-requested-tp-plan (acl2::pos first) (acl2::limit limit))
    (:instance acl2::m5d-exact-clock-count-for-any-cached-start (acl2::pos first) (acl2::count (1+ (- limit first))))
    (:instance acl2::m5d-prefix-entry-has-full-clock-budget (acl2::plan (acl2::tp-plan first (1+ (- limit first))))))
   :in-theory (union-theories '(ts-deadline-budget ts-run-initial acl2::m5d-prefix-entry-has-full-clock-budget
      natp unsigned-byte-p integer-range-p (:e expt) (:e integerp) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-deadline-clocks (first limit)
 (let ((n (1+ (- limit first))))
    (+ 14480 (* 2656040 n) (* 12160 first n) (* 6080 n (1- n)))))
(defthmd ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 limit) (<= first limit))
    (equal (ts-deadline-from-range first limit) (ts-deadline-clocks first limit)))
 :hints (("Goal" :use (ts-deadline-initial-budget ts-deadline-greedy-work-remaining-at-scoring)
   :in-theory (union-theories '(ts-deadline-from-range ts-deadline-clocks acl2::loghead-identity)
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-deadline-the-first-row-is-a-live-vocabulary-mac
 (implies (and (equal (ts-body-state env) (ts-deadline-head-state limit))
               (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-head-clock-live-mac-p env) (equal (svex-eval (ts-head-clock-field :age) env) 0)
        (equal (svex-eval (ts-head-clock-field :row) env) 0)
        (equal (svex-eval (ts-head-clock-field :column) env) 0)))
 :hints (("Goal" :use (ts-head-clock-live-flags-encode-an-enabled-core)
    :in-theory (union-theories '(ts-body-state ts-deadline-head-state ts-launch-observe ts-head-clock-live-mac-p
        cons-equal (:e unsigned-byte-p) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-deadline-terminal-pins-leave-the-observed-cursor-unchanged
 (implies (and (consp pins) (ts-run-contacts-p pins prior))
   (let ((last-state (ts-deadline-state-after pins prior)))
     (equal (ts-body-state (ts-row-edge-env next-rst next-rx last-state)) (ts-body-current nil last-state))))
 :hints (("Goal" :induct (ts-deadline-state-after pins prior)
     :in-theory (union-theories '(ts-deadline-state-after ts-run-contacts-p endp (:induction ts-deadline-state-after))
                  (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((consp (cdr pins)))
     :use ((:instance ts-run-after-state-is-independent-of-the-following-input-bits (rst (caar pins)) (rx (cadar pins))))
     :in-theory (union-theories '(ts-deadline-state-after ts-run-contacts-p ts-body-current ts-row-state-after
                ts-deadline-empty-pins endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(fgl::def-fgl-thm ts-deadline-sized-range-has-positive-length
 (let ((a (loghead 7 a)) (b (loghead 7 b))) (implies (<= a b) (< 0 (ts-deadline-clocks a b))))
 :rule-classes nil)
(local (defthmd ts-deadline-positive-range
 (implies (and (unsigned-byte-p 7 a) (unsigned-byte-p 7 b) (<= a b)) (< 0 (ts-deadline-clocks a b)))
 :hints (("Goal" :use (ts-deadline-sized-range-has-positive-length)
    :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd ts-deadline-a-decoded-step-enters-vocabulary-scoring-at-the-explicit-clock
 (let* ((limit (loghead 7 (1- (nth 5 regs)))) (after (ts-row-state-after prior (list rst rx)))
        (last-state (ts-deadline-state-after pins after)) (head (ts-row-edge-env next-rst next-rx last-state)))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached limit)
                (equal (len pins) (ts-deadline-clocks cached limit)) (ts-run-contacts-p pins after)
                (equal (svex-eval (ts-control-cancel-form) head) 0))
     (and (equal (ts-body-state head) (ts-deadline-head-state limit)) (ts-head-clock-live-mac-p head)
          (equal (svex-eval (ts-head-clock-field :row) head) 0)
          (equal (svex-eval (ts-head-clock-field :column) head) 0)
          (equal (svex-eval (ts-head-clock-field :age) head) 0))))
 :hints (("Goal" :use (ts-deadline-scoring-starts-at-the-closed-form-model-clock
          (:instance ts-deadline-positive-range (a cached) (b (loghead 7 (1- (nth 5 regs)))))
          (:instance ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock
             (first cached) (limit (loghead 7 (1- (nth 5 regs)))))
          (:instance ts-deadline-terminal-pins-leave-the-observed-cursor-unchanged (prior (ts-row-state-after prior (list rst rx))))
          (:instance ts-deadline-the-first-row-is-a-live-vocabulary-mac
             (env (ts-row-edge-env next-rst next-rx (ts-deadline-state-after pins (ts-row-state-after prior (list rst rx)))))
             (limit (loghead 7 (1- (nth 5 regs))))))
     :cases ((consp pins))
     :in-theory (union-theories '(ts-run-accepted-step-p ts-launch-agreement ts-deadline-from-range len (:e len)
          bitops::unsigned-byte-p-of-loghead (:e nfix) (:e integerp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
