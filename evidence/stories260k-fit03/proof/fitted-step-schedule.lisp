; Induction from a decoded STEP to the end of any pre-head model prefix.
(in-package "SV")
(include-book "fitted-engine-health" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm ts-run-decoded-loop-extents-fit-the-sampled-counters
 (implies (and (unsigned-byte-p 8 pc) (< pc 99) (unsigned-byte-p 7 pos))
   (let ((dec (s14-progress-decode pc pos)))
      (and (<= (nth 3 dec) 512) (<= (nth 4 dec) 256) (<= (nth 5 dec) 8))))
 :rule-classes nil)
(defthmd ts-run-source-domain-implies-the-physical-counter-widths
 (let ((s (list 1 0 pc age i j k ell pos limit)))
  (implies (and (s14-progress-domain s) (< pc 99))
   (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 9 i) (unsigned-byte-p 8 j)
        (unsigned-byte-p 3 k) (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))))
 :hints (("Goal" :use (ts-run-decoded-loop-extents-fit-the-sampled-counters)
    :in-theory (union-theories '(s14-progress-domain unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e integerp)
        car-cons cdr-cons (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(fgl::def-fgl-thm ts-run-model-clock-preserves-its-running-domain-before-vocabulary-scoring
 (let* ((pc (loghead 8 pc)) (age (loghead 7 age)) (i (loghead 9 i))
        (j (loghead 8 j)) (k (loghead 3 k)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit))
        (s (list 1 0 pc age i j k ell pos limit))
        (next (cadr (s14-progress-row s *m5d-vg-healthy-status*))))
 (implies (and (< pc 99) (s14-progress-domain s))
          (ts-body-canonical-active-p next)))
 :rule-classes nil)
(defthmd ts-run-domain-preserved-by-the-program
 (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
          (ts-body-canonical-active-p (ts-body-next-coordinate s)))
 :hints (("Goal" :use (ts-body-reference-advances-the-program-and-budget
       (:instance ts-run-source-domain-implies-the-physical-counter-widths
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
       (:instance ts-run-model-clock-preserves-its-running-domain-before-vocabulary-scoring
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
   :expand ((ts-body-canonical-active-p s))
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor
 (let ((s (ts-body-state env)))
  (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99)
                (equal (svex-eval (ts-control-cancel-form) env) 0))
           (ts-engine-active-p env)))
 :hints (("Goal" :use ((:instance ts-run-source-domain-implies-the-physical-counter-widths
             (pc (svex-eval (ts-launch-observe :pc) env)) (age (svex-eval (ts-launch-observe :age) env))
             (i (svex-eval (ts-launch-observe :row) env)) (j (svex-eval (ts-launch-observe :column) env))
             (k (svex-eval (ts-launch-observe :inner) env)) (ell (svex-eval (ts-launch-observe :layer) env))
             (pos (svex-eval (ts-launch-observe :position) env)) (limit (svex-eval (ts-launch-observe :limit) env))))
   :in-theory (union-theories '(ts-body-state ts-engine-active-p ts-body-canonical-active-p ts-product-clock-defined-operands-p
       ts-body-cursor-order ts-body-cursor-forms nth endp cons-equal unsigned-byte-p integer-range-p
       (:e natp) (:e expt) (:e <) (:e integerp) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-run-before-head-p (s pins)
 (declare (xargs :measure (len pins)))
 (if (endp pins) t
   (and (< (nth 2 s) 99) (ts-run-before-head-p (ts-body-next-coordinate s) (cdr pins)))))
(defun ts-run-contacts-p (pins prior)
 (if (endp pins) t
  (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior)))
    (and (bitp (car p)) (bitp (cadr p)) (equal (svex-eval (ts-control-cancel-form) env) 0)
         (ts-engine-ready-p env) (ts-run-contacts-p (cdr pins) (ts-row-state-after prior p))))))
(defthmd ts-run-one-clock-preserves-the-coordinate-agreement
 (let ((next (ts-row-state-after prior (car pins))))
  (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
                (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
   (and (equal (ts-body-current (cdr pins) next) (ts-body-next-coordinate s))
        (ts-body-canonical-active-p (ts-body-next-coordinate s)))))
 :hints (("Goal" :use ((:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget
       (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
       ts-run-domain-preserved-by-the-program
       (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
       (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
     :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
     :in-theory (union-theories '(ts-body-current ts-row-state-after endp car-cons cdr-cons) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(defun ts-run-induct (s pins prior)
 (declare (xargs :measure (len pins)))
 (if (endp pins) (list s prior)
   (ts-run-induct (ts-body-next-coordinate s) (cdr pins) (ts-row-state-after prior (car pins)))))
(defthmd ts-run-bounded-coordinates-through-the-whole-model-prefix
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
               (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
   (equal (ts-body-physical-coordinates pins prior) (ts-body-program-coordinates s pins)))
 :hints (("Goal" :induct (ts-run-induct s pins prior)
  :in-theory (union-theories '(ts-run-contacts-p ts-run-before-head-p ts-body-physical-coordinates
         ts-body-program-coordinates ts-run-one-clock-preserves-the-coordinate-agreement endp car-cons cdr-cons
         (:induction ts-run-induct)) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-run-one-clock-preserves-the-coordinate-agreement)
    :do-not '(preprocess) :do-not-induct t)))


(defun ts-run-initial (first limit) (list 1 0 0 0 0 0 0 0 first limit))
(defthmd ts-run-initial-range-is-in-the-program-domain
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 limit) (<= first limit))
   (ts-body-canonical-active-p (ts-run-initial first limit)))
 :hints (("Goal" :use (s14-accepted-range-enters-progress-domain)
       :in-theory (union-theories '(ts-run-initial ts-body-canonical-active-p nth car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-run-entry-views-have-the-same-initial-coordinate
 (implies (equal (ts-launch-cursor env) (ts-run-initial first limit))
          (equal (ts-body-state env) (ts-run-initial first limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-launch-cursor ts-run-initial cons-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-run-after-state-is-independent-of-the-following-input-bits
 (let ((after (ts-row-state-after prior (list rst rx))))
  (implies (and (bitp rst) (bitp rx))
     (equal (ts-body-state (ts-row-edge-env next-rst next-rx after))
            (ts-body-state (ts-row-edge-env nil nil after)))))
 :hints (("Goal" :use (
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :busy))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :busy) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :fault))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :fault) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :pc))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :pc) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :age))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :age) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :row))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :row) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :column))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :column) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :inner))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :inner) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :layer))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :layer) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :position))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :position) (next-rst nil) (next-rx nil))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :limit))
 (:instance ts-launch-the-physical-cursor-observes-each-update (field :limit) (next-rst nil) (next-rx nil)) )
 :in-theory (union-theories '(ts-body-state) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-run-accepted-step-p (rst rx prior receiver regs transmitter cached)
 (let* ((p (list rst rx)) (before (ts-row-edge-env rst rx prior))
        (packet (ts-link-packet-row (ts-link-core-row rst rx before) transmitter)))
    (and (ts-link-core-history-p (list p) prior)
         (ts-launch-agreement (list p) prior receiver regs transmitter cached)
         (ts-launch-packet-p packet (nth 6 receiver) regs))))
(defthmd ts-run-decoded-step-establishes-the-model-coordinate
 (implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
   (equal (ts-body-current pins (ts-row-state-after prior (list rst rx)))
          (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))))
 :hints (("Goal" :use ((:instance ts-launch-the-decoded-step-enters-the-first-model-instruction (pins (list (list rst rx))))
      (:instance ts-run-entry-views-have-the-same-initial-coordinate
         (env (ts-row-edge-env nil nil (ts-row-state-after prior (list rst rx)))) (first cached) (limit (loghead 7 (1- (nth 5 regs)))))
      (:instance ts-run-after-state-is-independent-of-the-following-input-bits (next-rst (caar pins)) (next-rx (cadar pins))))
      :in-theory (union-theories '(ts-run-accepted-step-p ts-launch-edge-matches-p ts-body-current ts-run-initial
                   ts-link-core-history-p endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-run-accepted-step-follows-the-reference-up-to-scoring
 (let* ((first cached) (limit (loghead 7 (1- (nth 5 regs)))) (s (ts-run-initial first limit))
        (after (ts-row-state-after prior (list rst rx))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= first limit)
                (ts-run-before-head-p s pins) (ts-run-contacts-p pins after))
      (equal (ts-body-physical-coordinates pins after) (ts-body-program-coordinates s pins))))
 :hints (("Goal" :use (ts-run-decoded-step-establishes-the-model-coordinate
        (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (loghead 7 (1- (nth 5 regs)))))
        (:instance ts-run-bounded-coordinates-through-the-whole-model-prefix
           (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))) (prior (ts-row-state-after prior (list rst rx)))))
     :in-theory (union-theories '(ts-run-accepted-step-p ts-launch-agreement bitops::unsigned-byte-p-of-loghead (:e nfix) (:e integerp)
           (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
