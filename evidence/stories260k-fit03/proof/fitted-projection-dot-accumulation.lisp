; Derive each projection row from the fitted MAC read, issue, capture and write clocks.
(in-package "SV")
(include-book "fitted-trained-multiply-add"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-wd-window-p (n pc row pins prior)
 (if (zp n) t
   (let ((i (1- n)))
    (and (ts-qn-bits-p (nth i pins)) (ts-ow-clock-p pc i row (ts-mp-env-at i pins prior))
         (ts-wd-window-p i pc row pins prior)))))
(local (defun ts-wd-count (n) (if (zp n) 0 (1+ (ts-wd-count (1- n))))))
(local (defthmd ts-wd-addressed-schedule-implies-common-clock-schedule
 (implies (ts-wd-window-p n pc row pins prior) (ts-ssm-window-p n pc pins prior))
 :hints (("Goal" :induct (ts-wd-count n)
   :in-theory (union-theories '((:induction ts-wd-count) ts-wd-window-p ts-ssm-window-p ts-ow-clock-p zp)
     (theory 'minimal-theory))))))
(local (defthmd ts-wd-window-clock
 (implies (and (natp n) (natp i) (< i n) (ts-wd-window-p n pc row pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-ow-clock-p pc i row (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-wd-count n) :in-theory (union-theories '((:induction ts-wd-count) ts-wd-window-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wd-both-instructions-select-the-projection-memory
 (implies (member-equal pc '(54 85)) (equal (ts-mw-accumulator-input pc) (ts-add-out nil)))
 :hints (("Goal" :in-theory (union-theories '(member-equal ts-mw-accumulator-input ts-add-out
      (:e ts-add-out-path) (:e ts-mw-path) (:e ts-mw-bank) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wd-read-clock
 (implies (and (member-equal pc '(54 85)) (ts-ow-clock-p pc age row env))
   (ts-pr-clock-p pc age row env))
 :hints (("Goal" :in-theory (union-theories '(member-equal ts-ow-clock-p ts-pr-clock-p car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-wd-both-macs-get-their-accumulator-from-the-original-addressed-cell
 (implies (and (member-equal pc '(54 85)) (ts-wd-window-p 8 pc row pins prior))
   (equal (svex-eval (ts-mw-accumulator-input pc) (ts-mp-env-at 2 pins prior)) (ts-addr-projection-word row prior)))
 :hints (("Goal" :use ((:instance ts-wd-window-clock (n 8) (i 0)) (:instance ts-wd-window-clock (n 8) (i 1))
     (:instance ts-wd-read-clock (age 0) (env (ts-mp-env-at 0 pins prior)))
     (:instance ts-wd-read-clock (age 1) (env (ts-mp-env-at 1 pins prior)))
     (:instance ts-pr-every-projection-reader-receives-the-original-addressed-forty-bit-word
       (p (nth 0 pins)) (q (nth 1 pins)) (r (nth 2 pins))))
   :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 2 pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env ts-wd-both-instructions-select-the-projection-memory
     (:e natp) (:e zp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-wd-index-arithmetic
 (implies (natp i) (and (equal (+ -1 1 i) i) (not (zp (+ 1 i))) (equal (+ 1 -1 i) i)))))
(local (defthmd ts-wd-following-state
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior) (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior)) :use ts-wd-index-arithmetic
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wd-indexed-write
 (let* ((data (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at i pins prior))))
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)) (ts-ow-clock-p pc i row (ts-mp-env-at i pins prior)) (unsigned-byte-p 6 probe))
   (equal (ts-addr-projection-word probe (ts-mp-state-at (1+ i) pins prior))
      (if (and (equal i 7) (equal row probe)) (4vec-concat 40 data 0) (ts-addr-projection-word probe (ts-mp-state-at i pins prior))))))
 :hints (("Goal" :use ((:instance ts-ow-each-projection-writer-stores-the-full-forty-bit-result-and-preserves-other-cells
    (age i) (p (nth i pins)) (prior (ts-mp-state-at i pins prior))) ts-wd-following-state)

  :in-theory (union-theories '(ts-mp-env-at (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wd-prefix-index-bound
 (implies (and (posp n) (<= n 7)) (and (natp (1- n)) (<= (1- n) 7) (not (equal (1- n) 7)) (equal (1+ (1- n)) n)))))
(local (defthmd ts-wd-before-retirement-every-row-holds
 (implies (and (natp n) (<= n 7) (ts-wd-window-p n pc row pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-addr-projection-word probe (ts-mp-state-at n pins prior)) (ts-addr-projection-word probe prior)))
 :hints (("Goal" :induct (ts-wd-count n)
       :in-theory (union-theories '((:induction ts-wd-count) natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-wd-prefix-index-bound (:instance ts-wd-indexed-write (i (1- n))))
       :expand ((ts-wd-window-p n pc row pins prior))
       :in-theory (union-theories '(natp posp zp ts-wd-prefix-index-bound (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :expand ((ts-mp-state-at n pins prior) (ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp) (theory 'minimal-theory))))))

; Each eight-clock window reads and writes the same addressed row.
(defun ts-wd-input-pair (pc pins prior)
 (let ((issue (ts-mp-env-at 2 pins prior)))
   (list (logext 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
         (logext 16 (svex-eval (ts-mw-activation pc) issue)))))
(defun ts-wd-known-operands-p (pc pins prior)
 (let ((issue (ts-mp-env-at 2 pins prior)))
  (and (unsigned-byte-p 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
       (unsigned-byte-p 16 (svex-eval (ts-mw-activation pc) issue))
       (implies (equal pc 54) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) issue))))))
(defun ts-wd-step (acc pair)
  (loghead 40 (+ acc (* (car pair) (cadr pair)))))
(local (defthmd ts-wd-forty-bit-word-is-its-own-store
 (implies (unsigned-byte-p 40 x) (equal (4vec-concat 40 x 0) x))
 :hints (("Goal" :in-theory (enable 4vec-concat bitops::logapp-of-j-0)))))
(local (defthmd ts-wd-selected-output-sites-are-macs
 (implies (member-equal pc '(54 85)) (member-equal pc *ts-mw-sites*))
 :hints (("Goal" :in-theory (enable member-equal)))))
(local (defthmd ts-wd-retirement-bus-reads-the-original-memory
 (let* ((acc (ts-addr-projection-word row prior)) (pair (ts-wd-input-pair pc pins prior)))
  (implies (and (member-equal pc '(54 85)) (ts-wd-window-p 8 pc row pins prior)
                (ts-wd-known-operands-p pc pins prior) (unsigned-byte-p 40 acc))
   (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior))
          (ts-wd-step acc pair))))
 :hints (("Goal" :use (ts-wd-selected-output-sites-are-macs ts-wd-both-macs-get-their-accumulator-from-the-original-addressed-cell
      (:instance ts-wd-addressed-schedule-implies-common-clock-schedule (n 8))
      ts-mw-all-eight-instructions-route-the-signed-dot-product-step-to-the-store-bus)
   :in-theory (union-theories '(ts-wd-input-pair ts-wd-known-operands-p ts-wd-step car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wd-last-clock-and-first-seven
 (implies (ts-wd-window-p 8 pc row pins prior)
   (and (ts-wd-window-p 7 pc row pins prior) (ts-qn-bits-p (nth 7 pins))
        (ts-ow-clock-p pc 7 row (ts-mp-env-at 7 pins prior))))
 :hints (("Goal" :expand ((ts-wd-window-p 8 pc row pins prior))
    :in-theory (union-theories '((:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-wd-whole-window-uses-the-retiring-bus
 (implies (and (ts-wd-window-p 8 pc row pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-addr-projection-word probe (ts-mp-state-at 8 pins prior))
         (if (equal probe row)
             (4vec-concat 40 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) 0)
           (ts-addr-projection-word probe prior))))
 :hints (("Goal" :use (ts-wd-last-clock-and-first-seven (:instance ts-wd-before-retirement-every-row-holds (n 7))
       (:instance ts-wd-indexed-write (i 7))) :cases ((equal probe row))
    :in-theory (union-theories '((:e binary-+) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-wd-the-two-projection-macs-update-the-selected-memory-row-with-the-signed-dot-step
 (let* ((acc (ts-addr-projection-word row prior)) (pair (ts-wd-input-pair pc pins prior)))
 (implies (and (member-equal pc '(54 85)) (ts-wd-window-p 8 pc row pins prior)
               (ts-wd-known-operands-p pc pins prior) (unsigned-byte-p 40 acc) (unsigned-byte-p 6 probe))
    (equal (ts-addr-projection-word probe (ts-mp-state-at 8 pins prior))
       (if (equal probe row) (ts-wd-step acc pair) (ts-addr-projection-word probe prior)))))
 :hints (("Goal" :cases ((equal probe row)) :use (ts-wd-retirement-bus-reads-the-original-memory ts-wd-whole-window-uses-the-retiring-bus
       (:instance ts-wd-forty-bit-word-is-its-own-store (x (ts-wd-step (ts-addr-projection-word row prior) (ts-wd-input-pair pc pins prior)))))

   :in-theory (union-theories '(ts-wd-step bitops::unsigned-byte-p-of-loghead
       (:e natp) (:e nfix) (:e <) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Induct over columns using the reference MAC and the physical memory state.
(defun ts-wd-run-p (pairs pc row chunks prior)
 (if (endp pairs) t
   (let ((pins (car chunks)))
    (and (ts-wd-window-p 8 pc row pins prior) (ts-wd-known-operands-p pc pins prior)
         (equal (ts-wd-input-pair pc pins prior) (car pairs))
         (ts-wd-run-p (cdr pairs) pc row (cdr chunks) (ts-mp-state-at 8 pins prior))))))
(defun ts-wd-after (pairs chunks prior)
 (if (endp pairs) prior
   (ts-wd-after (cdr pairs) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior))))
(local (defthmd ts-wd-reference-op
 (equal (acl2::s14-m1-op :mac acc w a) (+ acc (* w a)))
 :hints (("Goal" :in-theory (enable acl2::s14-m1-op acl2::tp-value)))))
(local (defthmd ts-wd-coefficient-update-modulo-forty
 (implies (and (integerp acc) (integerp term))
    (equal (loghead 40 (+ (loghead 40 acc) term)) (loghead 40 (+ acc term))))
 :hints (("Goal" :use ((:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x acc) (acl2::y term))
                (:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x (loghead 40 acc)) (acl2::y term)))
   :in-theory (disable loghead bitops::loghead-of-+-of-loghead-same) :do-not-induct t))))
(local (defthmd ts-wd-truncating-before-addition-preserves-the-stored-result
 (implies (and (integerp acc) (integerp w) (integerp a))
   (equal (ts-wd-step (loghead 40 acc) (list w a)) (loghead 40 (acl2::s14-m1-op :mac acc w a))))
 :hints (("Goal" :use ((:instance ts-wd-coefficient-update-modulo-forty (term (* w a))))
   :in-theory (union-theories '(ts-wd-step ts-wd-reference-op car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wd-step-agrees-with-the-fresh-dot-update
 (let ((xy (ts-wd-input-pair pc pins prior)))
  (implies (integerp acc)
    (and (integerp (acl2::s14-m1-op :mac acc (car xy) (cadr xy)))
         (equal (ts-wd-step (loghead 40 acc) xy) (loghead 40 (acl2::s14-m1-op :mac acc (car xy) (cadr xy)))))))
 :hints (("Goal" :use ((:instance ts-wd-truncating-before-addition-preserves-the-stored-result
            (w (car (ts-wd-input-pair pc pins prior))) (a (cadr (ts-wd-input-pair pc pins prior)))))
   :in-theory (union-theories '(ts-wd-input-pair ts-wd-reference-op car-cons cdr-cons acl2::logext-type) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-wd-induct (pairs chunks prior acc)
 (if (endp pairs) (list prior acc)
   (ts-wd-induct (cdr pairs) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior)
         (acl2::s14-m1-op :mac acc (caar pairs) (cadar pairs))))))
(local (defthmd ts-wd-run-head-and-tail
 (implies (and (consp pairs) (ts-wd-run-p pairs pc row chunks prior))
  (and (ts-wd-window-p 8 pc row (car chunks) prior) (ts-wd-known-operands-p pc (car chunks) prior)
       (equal (ts-wd-input-pair pc (car chunks) prior) (car pairs))
       (ts-wd-run-p (cdr pairs) pc row (cdr chunks) (ts-mp-state-at 8 (car chunks) prior))))
 :hints (("Goal" :expand ((ts-wd-run-p pairs pc row chunks prior))
    :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wd-one-column-advances-the-reference-accumulator
 (let* ((pins (car chunks)) (post (ts-mp-state-at 8 pins prior))
        (next (acl2::s14-m1-op :mac acc (caar pairs) (cadar pairs))))
 (implies (and (consp pairs) (ts-wd-run-p pairs pc row chunks prior) (member-equal pc '(54 85))
         (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (integerp acc)
         (equal (ts-addr-projection-word row prior) (loghead 40 acc)))
  (and (integerp next) (equal (ts-addr-projection-word row post) (loghead 40 next))
       (equal (ts-addr-projection-word probe post)
              (if (equal probe row) (loghead 40 next) (ts-addr-projection-word probe prior)))) ))
 :hints (("Goal" :use (ts-wd-run-head-and-tail (:instance ts-wd-the-two-projection-macs-update-the-selected-memory-row-with-the-signed-dot-step (pins (car chunks)))
      (:instance ts-wd-the-two-projection-macs-update-the-selected-memory-row-with-the-signed-dot-step (probe row) (pins (car chunks)))
      (:instance ts-wd-step-agrees-with-the-fresh-dot-update (pins (car chunks))))
    :cases ((equal probe row))
    :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead endp (:e nfix) (:e <) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-wd-a-sequence-of-fitted-macs-computes-the-reference-dot-and-preserves-other-rows
 (implies (and (member-equal pc '(54 85)) (ts-wd-run-p pairs pc row chunks prior)
          (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (integerp acc)
          (equal (ts-addr-projection-word row prior) (loghead 40 acc)))
   (equal (ts-addr-projection-word probe (ts-wd-after pairs chunks prior))
      (if (equal probe row) (loghead 40 (acl2::s14-dot-scan pairs acc)) (ts-addr-projection-word probe prior))))
 :hints (("Goal" :induct (ts-wd-induct pairs chunks prior acc)
    :in-theory (union-theories '((:induction ts-wd-induct) endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-wd-one-column-advances-the-reference-accumulator ts-wd-run-head-and-tail)
    :expand ((ts-wd-after pairs chunks prior) (acl2::s14-dot-scan pairs acc))
    :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-wd-after pairs chunks prior) (acl2::s14-dot-scan pairs acc))
       :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Instantiate the arithmetic fold with the two executable trained matrices.
(defun ts-wd-mac (scale-pc) (if (equal scale-pc 55) 54 85))
(defun ts-wd-trained-pairs (pc ell row ram tape)
 (acl2::s14-project-terms (ts-pr-columns pc) 0 (ts-pr-weights pc) (ts-pr-input-bank pc)
                          ell row ram (acl2::stories260k-fixed-rom) tape))
(local (fgl::def-fgl-thm ts-wd-signed-dot-survives-the-forty-bit-memory
 (implies (signed-byte-p 40 x) (equal (logext 40 (loghead 40 x)) x)) :rule-classes nil))
(defthmd ts-wd-a-complete-trained-output-row-produces-the-dot-used-by-the-divider
 (let* ((pairs (ts-wd-trained-pairs pc ell row ram tape))
        (after (ts-wd-after pairs chunks prior))
        (dot (ts-pr-dot pc ell row ram tape)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe)
               (equal (ts-addr-projection-word row prior) 0)
               (ts-wd-run-p pairs (ts-wd-mac pc) row chunks prior))
    (and (equal (ts-addr-projection-word probe after)
                (if (equal probe row) (loghead 40 dot) (ts-addr-projection-word probe prior)))
         (signed-byte-p 40 dot)
         (equal (logext 40 (ts-addr-projection-word row after)) dot))))
 :hints (("Goal" :use ((:instance ts-wd-a-sequence-of-fitted-macs-computes-the-reference-dot-and-preserves-other-rows
       (pairs (ts-wd-trained-pairs pc ell row ram tape)) (pc (ts-wd-mac pc)) (acc 0))
       (:instance ts-wd-a-sequence-of-fitted-macs-computes-the-reference-dot-and-preserves-other-rows
       (pairs (ts-wd-trained-pairs pc ell row ram tape)) (pc (ts-wd-mac pc)) (acc 0) (probe row))
       (:instance ts-wd-signed-dot-survives-the-forty-bit-memory (x (ts-pr-dot pc ell row ram tape)))
       (:instance ts-pr-the-two-executable-projections-scale-their-trained-dots (probe row)))
   :in-theory (union-theories '(ts-wd-trained-pairs ts-wd-mac ts-pr-dot
        (:e member-equal) (:e integerp) (:e loghead)
       (:e posp) (:e natp) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
