; Retain unaffected cells and scalars throughout each rotation instruction and extract every instruction start on one history.
(in-package "SV")
(include-book "fitted-trained-rotary-divider-instruction-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; A live rotation can overwrite a projection cell only at its two saturation sites.
(defun ts-rkeep-cell-p (pc row bank probe)
 (or (not (member-equal pc (ts-qa-writers bank))) (not (equal probe (ts-qa-destination bank pc row)))))
(local (defthmd ts-rkeep-pc-bounds
 (implies (member-equal pc *ts-rwalk-pcs*)
  (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-x-writers*)) (not (member-equal pc *ts-fw-norm-writers*))))
 :hints (("Goal" :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rkeep-size
 (implies (and (ts-rwalk-legal pc 0 row ell pos limit) (natp i) (< i (ts-ri-length pc)))
    (and (member-equal pc *ts-rwalk-pcs*) (unsigned-byte-p 10 row) (unsigned-byte-p 7 i)))
 :hints (("Goal" :in-theory (union-theories '(ts-rwalk-legal ts-ri-length natp unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rkeep-contacts
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp i) (< i (ts-ri-length pc)))
    (and (ts-qa-clock-p env) (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-launch-observe :pc) env) pc)
      (equal (svex-eval (ts-gain-row) env) row) (unsigned-byte-p 8 pc)
      (not (member-equal pc *ts-ret-x-writers*)) (not (member-equal pc *ts-fw-norm-writers*)))))
 :hints (("Goal" :use (ts-rkeep-size ts-rkeep-pc-bounds ts-ri-the-original-entry-fixes-the-instruction-age-pair-and-position-on-every-clock)
    :in-theory (union-theories '(ts-ri-entry-p ts-factor-clock-p ts-qa-clock-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rkeep-one-projection
 (let ((state (ts-mp-state-at i pins prior)) (p (nth i pins)))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp i) (< i (ts-ri-length pc))
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (ts-rkeep-cell-p pc row bank probe))
    (equal (ts-fr-word bank probe (ts-row-state-after state p)) (ts-fr-word bank probe state))))
 :hints (("Goal" :use (ts-rkeep-contacts
      (:instance ts-qa-on-any-live-clock-only-the-addressed-query-key-or-value-row-can-take-the-forty-bit-result (prior (ts-mp-state-at i pins prior)) (p (nth i pins))))
    :in-theory (union-theories '(ts-rkeep-cell-p ts-mp-env-at ts-qa-write-p (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rkeep-one-activation
 (let ((state (ts-mp-state-at i pins prior)) (p (nth i pins)))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp i) (< i (ts-ri-length pc)) (unsigned-byte-p 6 probe))
    (and (equal (ts-x-word probe (ts-row-state-after state p)) (ts-x-word probe state))
         (equal (ts-head-activation-column-word probe (ts-row-state-after state p)) (ts-head-activation-column-word probe state)))))
 :hints (("Goal" :use (ts-rkeep-contacts
       (:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell (prior (ts-mp-state-at i pins prior)) (p (nth i pins)))
       (:instance ts-fw-every-instruction-outside-the-three-normalizers-preserves-all-normalized-activation-cells (prior (ts-mp-state-at i pins prior)) (p (nth i pins))))
    :in-theory (union-theories '(ts-mp-env-at (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rkeep-previous
 (implies (and (natp n) (not (zp n)) (natp size) (<= n size))
     (and (natp (1- n)) (<= (1- n) size) (< (1- n) size) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable natp zp)))))
(local (defun ts-rkeep-count (n) (if (zp n) 0 (1+ (ts-rkeep-count (1- n))))))
(defthmd ts-rkeep-each-rotary-instruction-preserves-the-unwritten-projection-cell
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (<= n (ts-ri-length pc)) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (ts-rkeep-cell-p pc row bank probe))
    (equal (ts-fr-word bank probe (ts-mp-state-at n pins prior)) (ts-fr-word bank probe prior)))
 :hints (("Goal" :induct (ts-rkeep-count n) :in-theory (union-theories '((:induction ts-rkeep-count) ts-mp-state-at zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-rkeep-previous (size (ts-ri-length pc))) (:instance ts-rkeep-one-projection (i (1- n))))
    :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(natp zp (:t ts-ri-length)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rkeep-each-rotary-instruction-preserves-the-unwritten-activations
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (<= n (ts-ri-length pc)) (unsigned-byte-p 6 probe))
    (and (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)) (equal (ts-head-activation-column-word probe (ts-mp-state-at n pins prior)) (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :induct (ts-rkeep-count n) :in-theory (union-theories '((:induction ts-rkeep-count) ts-mp-state-at zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-rkeep-previous (size (ts-ri-length pc))) (:instance ts-rkeep-one-activation (i (1- n))))
    :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(natp zp (:t ts-ri-length)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rkeep-next-state
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior) (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-rkeep-scalar-step
 (let ((v (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at i pins prior))))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp i) (< i (ts-ri-length pc))
               (booleanp b) (member-equal pc (ts-rr-scalar-sites b)) (unsigned-byte-p 64 v))
    (equal (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at (1+ i) pins prior)) v)))
 :hints (("Goal" :use (ts-rkeep-contacts
      (:instance ts-rr-other-rotary-instructions-preserve-the-selected-scalar (prior (ts-mp-state-at i pins prior))
           (p (nth i pins)) (q (nth (1+ i) pins))))
   :in-theory (union-theories '(ts-rkeep-next-state ts-mp-env-at ts-factor-rising-env natp (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rkeep-each-rotary-instruction-preserves-the-unwritten-b-or-c-scalar
 (let ((v (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at 0 pins prior))))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (<= n (ts-ri-length pc)) (booleanp b)
           (member-equal pc (ts-rr-scalar-sites b)) (unsigned-byte-p 64 v))
    (equal (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at n pins prior)) v)))
 :hints (("Goal" :induct (ts-rkeep-count n) :in-theory (union-theories '((:induction ts-rkeep-count) zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-rkeep-previous (size (ts-ri-length pc))) (:instance ts-rkeep-scalar-step (i (1- n))))
    :in-theory (union-theories '(natp zp (:t ts-ri-length)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-rkeep-rotation-p (ell pos limit pins prior)
 (and (ts-rwalk-domain ell pos limit) (ts-resreg-state-p (ts-rwalk-coordinate 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p 14592 pins prior)))
(local (defthmd ts-rkeep-zero-positive
 (and (natp (ts-ri-length pc)) (< 0 (ts-ri-length pc)))
 :hints (("Goal" :in-theory (enable ts-ri-length)))))
(local (defthmd ts-rkeep-layout
 (let* ((k (ts-ri-offset pc row)) (duration (ts-ri-length pc)))
 (implies (ts-rwalk-legal pc 0 row ell pos limit)
    (and (natp k) (<= k 14592) (natp (+ k duration)) (<= (+ k duration) 14592)
        (equal (ts-rwalk-coordinate k ell pos limit) (ts-rwalk-point pc 0 row ell pos limit)))))
 :hints (("Goal" :use (ts-rkeep-zero-positive
      (:instance ts-ri-all-instruction-boundaries-are-the-original-rotary-time-slices (i 0))
      (:instance ts-ri-all-instruction-boundaries-are-the-original-rotary-time-slices (i (ts-ri-length pc))))
    :in-theory (union-theories '(ts-ri-layout ts-ri-coordinate natp acl2::unicity-of-0 acl2::commutativity-of-+ fix (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-rkeep-first-shift
 (implies (natp k) (equal (nth 0 (nthcdr k pins)) (nth k pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))
(defthmd ts-rkeep-the-original-rotation-history-supplies-every-instruction-entry
 (let ((k (ts-ri-offset pc row)))
  (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit))
    (ts-ri-entry-p pc row ell pos limit (nthcdr k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :use (ts-rkeep-layout ts-rkeep-zero-positive
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 14592) (i (ts-ri-offset pc row)))
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 14592) (i (+ (ts-ri-offset pc row) (ts-ri-length pc))))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (n (ts-ri-length pc)) (k (ts-ri-offset pc row)))
       (:instance ts-rwalk-one-rotary-entry-determines-every-clock-and-both-engine-schedules-through-cache-entry (n (ts-ri-offset pc row))))
    :in-theory (union-theories '(ts-rkeep-rotation-p ts-ri-entry-p ts-rkeep-first-shift (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
