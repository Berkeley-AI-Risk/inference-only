; Locate all 512 physical score writes from the decoded service request.
(in-package "SV")
(include-book "fitted-scoring-deadline" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defun ts-clearing-entry (limit) (list 1 0 98 0 0 0 0 0 limit limit))
(fgl::def-fgl-thm ts-clearing-no-instruction-can-bypass-the-first-clear
 (let* ((pc (loghead 8 pc)) (age (loghead 7 age)) (i (loghead 9 i)) (j (loghead 8 j)) (k (loghead 3 k))
        (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit))
        (s (list 1 0 pc age i j k ell pos limit))
        (next (cadr (s14-progress-row s *m5d-vg-healthy-status*))))
  (implies (and (< pc 98) (s14-progress-domain s))
     (or (< (nth 2 next) 98) (equal next (ts-clearing-entry limit)))))
 :rule-classes nil)
(fgl::def-fgl-thm ts-clearing-initial-budget-includes-4096-clear-clocks
 (equal (ts-deadline-budget (ts-clearing-entry (loghead 7 limit))) 274448)
 :rule-classes nil)
(fgl::def-fgl-thm ts-clearing-sized-entry-in-domain
 (ts-body-canonical-active-p (ts-clearing-entry (loghead 7 limit))) :rule-classes nil)
(defthmd ts-clearing-entry-coordinates
 (and (equal (nth 2 (ts-clearing-entry limit)) 98) (equal (nth 9 (ts-clearing-entry limit)) limit))
 :hints (("Goal" :in-theory (union-theories '(ts-clearing-entry nth car-cons cdr-cons (:e zp) (:e binary-+)) (theory 'minimal-theory)))))
(defthmd ts-clearing-entry-is-4096-clocks-before-scoring
 (implies (unsigned-byte-p 7 limit) (equal (ts-deadline-count (ts-clearing-entry limit)) 4096))
 :hints (("Goal" :use ((:instance ts-deadline-count-is-the-difference-of-reference-budgets (s (ts-clearing-entry limit)))
     ts-clearing-sized-entry-in-domain ts-clearing-initial-budget-includes-4096-clear-clocks ts-deadline-greedy-work-remaining-at-scoring)
     :in-theory (union-theories '(ts-clearing-entry-coordinates acl2::loghead-identity (:e <) (:e equal) (:e binary-+) (:e unary--))
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-clearing-no-program-step-can-skip-logit-clearing
 (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 98))
   (let ((next (ts-body-next-coordinate s)))
    (and (equal (nth 9 next) (nth 9 s))
         (or (< (nth 2 next) 98) (equal next (ts-clearing-entry (nth 9 s)))))))
 :hints (("Goal" :use (ts-body-reference-advances-the-program-and-budget ts-deadline-no-program-step-can-skip-vocabulary-entry
       (:instance ts-run-source-domain-implies-the-physical-counter-widths
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
       (:instance ts-clearing-no-instruction-can-bypass-the-first-clear
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
   :expand ((ts-body-canonical-active-p s))
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-clearing-the-limit-of-a-pre-head-coordinate-is-in-range
 (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99)) (unsigned-byte-p 7 (nth 9 s)))
 :hints (("Goal" :use ((:instance ts-run-source-domain-implies-the-physical-counter-widths
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
     :in-theory (union-theories '(ts-body-canonical-active-p) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-clearing-earlier-program-states-have-more-than-4096-clocks-left
 (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 98)) (< 4096 (ts-deadline-count s)))
 :hints (("Goal" :induct (ts-deadline-count s)
    :in-theory (union-theories '((:induction ts-deadline-count)) (theory 'minimal-theory)))
   ("Subgoal *1/1" :use (ts-clearing-no-program-step-can-skip-logit-clearing
        ts-run-domain-preserved-by-the-program ts-clearing-the-limit-of-a-pre-head-coordinate-is-in-range
        (:instance ts-clearing-entry-is-4096-clocks-before-scoring (limit (nth 9 s))))
      :expand ((ts-deadline-count s)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/2" :use (ts-clearing-no-program-step-can-skip-logit-clearing
        ts-run-domain-preserved-by-the-program ts-clearing-the-limit-of-a-pre-head-coordinate-is-in-range
        (:instance ts-clearing-entry-is-4096-clocks-before-scoring (limit (nth 9 s))))
      :expand ((ts-deadline-count s)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-clearing-program-is-at-the-first-clear-on-its-clock
 (implies (and (ts-body-canonical-active-p s)
               (or (< (nth 2 s) 98) (equal s (ts-clearing-entry (nth 9 s))))
               (equal (+ 4096 (len pins)) (ts-deadline-count s)))
          (equal (ts-deadline-model-end s pins) (ts-clearing-entry (nth 9 s))))
 :hints (("Goal" :induct (ts-deadline-induct s pins)
    :in-theory (union-theories '((:induction ts-deadline-induct) ts-deadline-model-end ts-clearing-entry-coordinates
       len endp (:e <) (:e len) (:type-prescription len) (:type-prescription ts-deadline-count)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-clearing-no-program-step-can-skip-logit-clearing ts-run-domain-preserved-by-the-program
        ts-clearing-the-limit-of-a-pre-head-coordinate-is-in-range
        (:instance ts-clearing-entry-is-4096-clocks-before-scoring (limit (nth 9 s))))
     :expand ((ts-deadline-count s))
     :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use (ts-clearing-earlier-program-states-have-more-than-4096-clocks-left)
     :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-clearing-the-first-clear-is-at-the-explicit-model-clock
 (let* ((limit (loghead 7 (1- (nth 5 regs)))) (after (ts-row-state-after prior (list rst rx))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached limit)
                (equal (+ 4096 (len pins)) (ts-deadline-clocks cached limit)) (ts-run-contacts-p pins after))
     (and (consp pins)
          (equal (ts-body-current nil (ts-deadline-state-after pins after)) (ts-clearing-entry limit)))))
 :hints (("Goal" :use (ts-run-accepted-step-follows-the-reference-up-to-scoring
       (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (loghead 7 (1- (nth 5 regs)))))
       (:instance ts-deadline-count-is-the-difference-of-reference-budgets (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))))
       (:instance ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock (first cached) (limit (loghead 7 (1- (nth 5 regs)))))
       (:instance ts-deadline-a-prefix-within-the-count-stays-in-the-body (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))))
       (:instance ts-clearing-earlier-program-states-have-more-than-4096-clocks-left (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))))
       (:instance ts-clearing-program-is-at-the-first-clear-on-its-clock (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))))
       (:instance ts-deadline-final-physical-coordinate (prior (ts-row-state-after prior (list rst rx))))
       (:instance ts-deadline-final-program-coordinate (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))))))
    :cases ((consp pins))
    :in-theory (union-theories '(ts-run-initial ts-run-accepted-step-p ts-launch-agreement bitops::unsigned-byte-p-of-loghead
        ts-deadline-from-range len (:e len) nth car-cons cdr-cons (:e zp) (:e binary-+) (:e integerp) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-clearing-the-entry-state-sets-the-logit-clear-condition
 (implies (and (equal (ts-body-state env) (ts-clearing-entry limit))
               (equal (svex-eval (ts-control-cancel-form) env) 0))
      (ts-head-entry-clear-at-position-p env 0))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-clearing-entry ts-launch-observe ts-head-entry-clear-at-position-p
       ts-head-entry-eligible-p ts-head-entry-clear-position ts-head-clock-control-word ts-head-clock-pack-three-bits
       ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e 4vec-concat) (:e unsigned-byte-p) cons-equal
       (:e integerp) (:e natp) (:e binary-*) (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
(defun ts-clearing-clock-pins-p (pins prior)
 (if (endp pins) t
   (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior)))
     (and (bitp (car p)) (bitp (cadr p)) (equal (svex-eval (ts-control-cancel-form) env) 0)
          (ts-clearing-clock-pins-p (cdr pins) (ts-row-state-after prior p))))))
(defun ts-clearing-window-induct (history prior pos)
 (if (endp history) (list prior pos)
   (ts-clearing-window-induct (cdr history) (ts-row-state-after prior (car history)) (1+ pos))))
(defthmd ts-clearing-uncancelled-pins-supply-both-vocabulary-windows
 (and (implies (and (ts-clearing-clock-pins-p history prior) (natp pos) (<= (+ pos (len history)) 4096))
               (ts-head-entry-live-clear-window-p history prior pos))
      (implies (and (ts-clearing-clock-pins-p history prior) (natp pos) (<= (+ pos (len history)) 262144))
               (ts-head-clock-uncanceled-window-p history prior pos)))
 :hints (("Goal" :induct (ts-clearing-window-induct history prior pos)
  :in-theory (union-theories '((:induction ts-clearing-window-induct) ts-head-entry-live-clear-window-p
       ts-head-clock-uncanceled-window-p ts-clearing-clock-pins-p natp len endp (:type-prescription len)
       (:e len) (:e <) (:e binary-+) (:e integerp) car-cons cdr-cons) (theory 'minimal-theory)))))


(defun ts-clearing-frame (rst rx prior prefix)
  (ts-deadline-state-after prefix (ts-row-state-after prior (list rst rx))))
(defun ts-clearing-request-p (rst rx prior receiver regs transmitter cached prefix clears scan)
 (let* ((limit (loghead 7 (1- (nth 5 regs)))) (after (ts-row-state-after prior (list rst rx)))
        (frame (ts-clearing-frame rst rx prior prefix)))
  (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached limit)
       (equal (+ 4096 (len prefix)) (ts-deadline-clocks cached limit)) (ts-run-contacts-p prefix after)
       (equal (len clears) 4096) (ts-clearing-clock-pins-p clears frame)
       (equal (len scan) 262144) (ts-clearing-clock-pins-p scan (ts-row-replay clears frame)))))
(local (defthmd ts-clearing-nonempty-pin-window-starts-uncancelled
 (implies (and (consp pins) (ts-clearing-clock-pins-p pins prior))
    (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env (caar pins) (cadar pins) prior)) 0))
 :hints (("Goal" :expand ((ts-clearing-clock-pins-p pins prior))
    :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd ts-clearing-service-reaches-the-start-of-the-logit-clear-window
 (let* ((frame (ts-clearing-frame rst rx prior prefix))
        (start (ts-row-edge-env (caar clears) (cadar clears) frame)))
  (implies (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
           (ts-head-entry-clear-at-position-p start 0)))
 :hints (("Goal" :use ((:instance ts-clearing-the-first-clear-is-at-the-explicit-model-clock (pins prefix))
          (:instance ts-deadline-terminal-pins-leave-the-observed-cursor-unchanged (pins prefix)
             (prior (ts-row-state-after prior (list rst rx))) (next-rst (caar clears)) (next-rx (cadar clears)))
          (:instance ts-clearing-the-entry-state-sets-the-logit-clear-condition (limit (loghead 7 (1- (nth 5 regs))))
             (env (ts-row-edge-env (caar clears) (cadar clears) (ts-clearing-frame rst rx prior prefix)))))
    :cases ((consp clears))
    :in-theory (union-theories '(ts-clearing-request-p ts-clearing-frame ts-clearing-nonempty-pin-window-starts-uncancelled
                      len (:e len) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-clearing-the-accepted-service-request-supplies-the-vocabulary-schedule
 (let* ((frame (ts-clearing-frame rst rx prior prefix))
        (start (ts-row-replay clears frame)) (first (ts-head-arithmetic-slot-env 0 scan start)))
  (implies (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
     (and (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
          (ts-head-entry-live-clear-window-p clears frame 0)
          (equal (svex-eval (ts-control-cancel-form) first) 0)
          (ts-head-clock-uncanceled-window-p scan start 0))))
 :hints (("Goal" :use (ts-clearing-service-reaches-the-start-of-the-logit-clear-window
      (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history clears)
         (prior (ts-clearing-frame rst rx prior prefix)) (pos 0))
      (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history scan)
         (prior (ts-row-replay clears (ts-clearing-frame rst rx prior prefix))) (pos 0)))
    :cases ((consp scan))
    :in-theory (union-theories '(ts-clearing-request-p ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
            ts-clearing-nonempty-pin-window-starts-uncancelled nth len (:e len) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp) (:e natp) (:e <))
                         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-clearing-accepted-step-writes-each-original-model-score
 (let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs)))) (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) scan start))
        (score (ts-head-logit-reference-row-score row pos ram tape)) (word (loghead 40 score)))
  (implies (and (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape)
                (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
     (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
          (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) store)) score)
          (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
          (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
          (equal (svex-eval (ts-sampler-write-data-form plane) store)
                 (if (equal plane 0) (4vec-part-select 0 32 word) (4vec-part-select 32 8 word))))))
 :hints (("Goal" :use (ts-clearing-the-accepted-service-request-supplies-the-vocabulary-schedule
        (:instance ts-head-logit-cleared-head-scan-writes-each-reference-score
          (frame (ts-clearing-frame rst rx prior prefix)) (pins scan) (pos (loghead 7 (1- (nth 5 regs))))))
   :in-theory (union-theories '(ts-clearing-request-p (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-clearing-accepted-step-starts-sampling-at-the-maximum-original-model-score
 (let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (first (ts-head-arithmetic-slot-env 0 scan start)) (pos (loghead 7 (1- (nth 5 regs))))
        (next (ts-row-edge-env next-rst next-rx (ts-head-arithmetic-slot-state 262144 scan start))))
  (implies (and (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (equal (svex-eval (ts-control-phase-form) first) 0)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
     (and (equal (svex-eval (ts-control-phase-form) next) 1)
          (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
          (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                 (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape))))))
 :hints (("Goal" :use (ts-clearing-the-accepted-service-request-supplies-the-vocabulary-schedule
           (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined
             (frame (ts-clearing-frame rst rx prior prefix))
             (normalized (ts-head-logit-reference-normalization (loghead 7 (1- (nth 5 regs))) ram tape)))
           (:instance ts-head-maximum-fitted-sampler-starts-with-the-original-reference-maximum
             (frame (ts-clearing-frame rst rx prior prefix)) (pins scan) (pos (loghead 7 (1- (nth 5 regs))))))
    :in-theory (union-theories '(ts-clearing-request-p ts-head-maximum-qualified-scan-p (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
