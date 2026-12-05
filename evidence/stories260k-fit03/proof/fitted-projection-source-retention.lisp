; Preserve the attention or gate source vector while all trained matrix rows consume it.
(in-package "SV")
(include-book "fitted-projection-fetched-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Decode the actual write enable for each source RAM.
(defconst *ts-src-projection-steps* '(53 54 55 56 84 85 86 87))
(defun ts-src-raw (high next) (ts-add-reg (ts-ac-path high "ram_MEM") next))
(defun ts-src-selector (high) (ts-head-activation-argument 1 (ts-src-raw high t)))
(defun ts-src-enable (high) (ts-head-activation-argument 0 (ts-src-selector high)))
(defun ts-src-update (high) (ts-head-activation-argument 1 (ts-src-selector high)))
(defun ts-src-form (high)
 (svex-call 'concat (list 16384 (svex-call '?* (list (ts-src-enable high) (ts-src-update high) (ts-src-raw high nil))) 0)))
(local (defthmd ts-src-physical-write-shape
 (implies (booleanp high) (equal (svex-eval (ts-src-raw high t) env) (svex-eval (ts-src-form high) env)))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp (:e ts-src-raw) (:e ts-src-form) (:e equal)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))
(defun ts-src-guarded-enable (high)
  (ts-qd-selected (ts-gm-sites *ts-src-projection-steps*) (ts-src-enable high)))
(ts-factor-compare (ts-src-guarded-enable nil) (ts-sscan-zero) ts-src-projection-clocks-disable-attention-ram-writes)
(ts-factor-compare (ts-src-guarded-enable t) (ts-sscan-zero) ts-src-projection-clocks-disable-gate-ram-writes)
(local (defthmd ts-src-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-src-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-src-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-src-known-equality ts-src-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))


(local (defthmd ts-src-inactive-write-selects-storage
 (implies (equal (svex-eval form env) 0)
   (equal (svex-eval (svex-call '?* (list form yes no)) env) (svex-eval no env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 4vec-? 3vec-?*)))))

(local (defthmd ts-src-nonwriter-keeps-the-entire-bank
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
  (implies (and (booleanp high) (unsigned-byte-p 8 pc) (member-equal pc *ts-src-projection-steps*))
    (equal (svex-eval (ts-src-raw high t) env) (4vec-concat 16384 (svex-eval (ts-src-raw high nil) env) 0))))
 :hints (("Goal" :cases (high) :use (ts-src-projection-clocks-disable-attention-ram-writes
        ts-src-projection-clocks-disable-gate-ram-writes ts-src-physical-write-shape
        (:instance ts-probability-true-guard-selects-the-expression (en (ts-gm-sites *ts-src-projection-steps*)) (rhs (ts-src-enable high))))
   :in-theory (union-theories '(booleanp ts-src-form ts-src-guarded-enable ts-sscan-zero ts-qd-selected ts-src-sites-equality
        ts-src-inactive-write-selects-storage ts-row-eval-constant-width-concat ts-row-eval-of-integer
        (:e integer-listp) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

; Follow an arbitrary retained physical word across the sampled clock.
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-src-plane-ignores-upper-framing
  (implies (unsigned-byte-p 9 row)
   (equal (4vec-part-select (* 32 row) 32 (4vec-concat 16384 word 0)) (4vec-part-select (* 32 row) 32 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-src-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-src-projection-ram-binding
 (implies (booleanp high) (equal (svex-eval (ts-ac-bank high) (ts-qn-env p prior))
                (svex-env-lookup (s14-public-register-key (ts-ac-path high "ram_MEM")) prior)))
 :hints (("Goal" :cases (high) :use ((:instance ts-src-old-register-lookup (path (ts-ac-path high "ram_MEM"))))
    :in-theory (union-theories '(booleanp ts-ac-bank (:e ts-ac-path) (:e ts-head-weight-path-compatible-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-src-nonwriter-keeps-the-original-projection-lanes
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (ts-qn-bits-p p) (unsigned-byte-p 9 probe) (booleanp high) (unsigned-byte-p 8 pc) (member-equal pc *ts-src-projection-steps*))
    (equal (ts-ac-plane-word high probe (ts-row-state-after prior p)) (ts-ac-plane-word high probe prior))))
 :hints (("Goal" :use ((:instance ts-src-nonwriter-keeps-the-entire-bank (env (ts-qn-env p prior)))
       (:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-ac-path high "ram_MEM")) (rst (car p)) (rx (cadr p)))
       (:instance ts-src-plane-ignores-upper-framing (row probe) (word (svex-eval (ts-src-raw high nil) (ts-qn-env p prior))))
       ts-src-projection-ram-binding)
   :in-theory (union-theories '(ts-ac-plane-word ts-add-reg ts-src-raw ts-ac-bank ts-qn-env ts-qn-bits-p ts-row-state-after
             car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-src-clear-accumulate-and-scale-preserve-every-original-activation-cell
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (ts-qn-bits-p p) (booleanp high) (unsigned-byte-p 9 probe)
          (unsigned-byte-p 8 pc) (member-equal pc *ts-src-projection-steps*))
    (equal (ts-ac-source-word high probe (ts-row-state-after prior p)) (ts-ac-source-word high probe prior))))
 :hints (("Goal" :use (ts-src-nonwriter-keeps-the-original-projection-lanes)
  :in-theory (union-theories '(ts-ac-source-word) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Preserve the entire source span through one multiply-add.
(local (defun ts-src-count (n) (if (zp n) 0 (1+ (ts-src-count (1- n))))))

(local (defthmd ts-src-entire-projection-instruction-holds-every-source-cell
 (implies (and (member-equal pc '(53 54 55 56 84 85 86 87)) (ts-wd-window-p n pc row pins prior) (booleanp high) (unsigned-byte-p 9 probe))
   (equal (ts-ac-source-word high probe (ts-mp-state-at n pins prior)) (ts-ac-source-word high probe prior)))
 :hints (("Goal" :induct (ts-src-count n) :in-theory (union-theories '((:induction ts-src-count)
     ts-wd-window-p ts-ow-clock-p ts-mp-state-at ts-factor-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-src-clear-accumulate-and-scale-preserve-every-original-activation-cell
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-wd-window-p ts-ow-clock-p ts-factor-clock-p ts-mp-env-at ts-mp-state-at member-equal
        (:e unsigned-byte-p) (:e member-equal) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun-sk ts-src-input-vector-agrees-p (pc prior ram tape)
 (forall probe (implies (and (natp probe) (< probe (ts-pr-columns pc)))
               (ts-pair-source-agrees-p pc probe prior ram tape)))
 :rewrite :direct)
(local (defthmd ts-src-model-columns-fit-the-physical-bank
 (implies (and (natp probe) (< probe (ts-pr-columns pc))) (unsigned-byte-p 9 probe))
 :hints (("Goal" :in-theory (enable ts-pr-columns unsigned-byte-p integer-range-p)))))
(local (defthmd ts-src-complete-mac-holds-an-arbitrary-source-cell
 (implies (and (member-equal pc '(55 86)) (ts-wd-window-p 8 (ts-wd-mac pc) row pins prior)
               (natp probe) (< probe (ts-pr-columns pc)))
  (equal (ts-ac-source-word (ts-pair-gate-p pc) probe (ts-mp-state-at 8 pins prior))
         (ts-ac-source-word (ts-pair-gate-p pc) probe prior)))
 :hints (("Goal" :use (ts-src-model-columns-fit-the-physical-bank
     (:instance ts-src-entire-projection-instruction-holds-every-source-cell (n 8) (pc (ts-wd-mac pc)) (high (ts-pair-gate-p pc))))
   :in-theory (union-theories '(ts-wd-mac ts-pair-gate-p booleanp member-equal car-cons cdr-cons (:e car) (:e cdr)
     (:e consp) (:e equal) (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-src-a-complete-multiply-add-retains-the-original-source-vector
 (implies (and (member-equal pc '(55 86)) (ts-wd-window-p 8 (ts-wd-mac pc) row pins prior)
          (ts-src-input-vector-agrees-p pc prior ram tape))
   (ts-src-input-vector-agrees-p pc (ts-mp-state-at 8 pins prior) ram tape))
 :hints (("Goal" :use ((:instance ts-src-complete-mac-holds-an-arbitrary-source-cell
   (probe (ts-src-input-vector-agrees-p-witness pc (ts-mp-state-at 8 pins prior) ram tape)))
   (:instance ts-src-input-vector-agrees-p-necc (probe (ts-src-input-vector-agrees-p-witness pc (ts-mp-state-at 8 pins prior) ram tape))))
  :expand ((ts-src-input-vector-agrees-p pc (ts-mp-state-at 8 pins prior) ram tape))
  :in-theory (union-theories '(ts-pair-source-agrees-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

; Advance that invariant through all columns and all output rows.
(defun ts-src-windows-p (n pc ell row column chunks prior)
 (if (zp n) t
  (let ((pins (car chunks)))
   (and (ts-wd-window-p 8 (ts-wd-mac pc) row pins prior)
        (ts-pair-coordinates-p pc ell row column pins prior)
        (implies (equal pc 55) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior))))
        (ts-src-windows-p (1- n) pc ell row (1+ column) (cdr chunks) (ts-mp-state-at 8 pins prior))))))
(defun ts-src-after (n chunks prior)
 (if (zp n) prior
   (ts-src-after (1- n) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior))))
(local (defthmd ts-src-window-schedule-reaches-the-next-column
 (implies (and (not (zp n)) (ts-src-windows-p n pc ell row column chunks prior))
   (and (ts-wd-window-p 8 (ts-wd-mac pc) row (car chunks) prior)
        (ts-pair-coordinates-p pc ell row column (car chunks) prior)
        (implies (equal pc 55) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 (car chunks) prior))))
        (ts-src-windows-p (1- n) pc ell row (1+ column) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior))))
 :hints (("Goal" :expand ((:free (pc) (ts-src-windows-p n pc ell row column chunks prior)))
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-src-original-vector-supplies-the-current-column-and-remains-valid
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-wd-window-p 8 (ts-wd-mac pc) row pins prior)
       (ts-pair-coordinates-p pc ell row column pins prior))
  (and (ts-src-input-vector-agrees-p pc (ts-mp-state-at 8 pins prior) ram tape)
       (ts-pair-source-agrees-p pc column prior ram tape)))
 :hints (("Goal" :use (ts-src-a-complete-multiply-add-retains-the-original-source-vector
       (:instance ts-src-input-vector-agrees-p-necc (probe column)))
    :in-theory (union-theories '(ts-pair-coordinates-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-src-induct (n column chunks prior)
 (if (zp n) (list column chunks prior)
   (ts-src-induct (1- n) (1+ column) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior)))))
(defthmd ts-src-all-macs-in-a-trained-row-retain-and-read-the-original-vector
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (ts-src-windows-p n pc ell row column chunks prior))
   (and (ts-pair-input-windows-p n pc ell row column chunks prior ram tape)
        (ts-src-input-vector-agrees-p pc (ts-src-after n chunks prior) ram tape)))
 :hints (("Goal" :induct (ts-src-induct n column chunks prior)
    :in-theory (union-theories '((:induction ts-src-induct) zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-src-window-schedule-reaches-the-next-column
               (:instance ts-src-original-vector-supplies-the-current-column-and-remains-valid (pins (car chunks))))
    :expand ((:free (pc) (ts-pair-input-windows-p n pc ell row column chunks prior ram tape))
             (ts-src-after n chunks prior))
     :in-theory (union-theories '(zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-pair-input-windows-p n pc ell row column chunks prior ram tape) (ts-src-after n chunks prior))
    :in-theory (union-theories '(zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-src-counted-macs-end-in-the-same-physical-state
 (equal (ts-wd-after (acl2::s14-project-terms n column weights src ell row ram rom tape) chunks prior)
        (ts-src-after n chunks prior))
 :hints (("Goal" :induct (ts-src-induct n column chunks prior)
    :in-theory (union-theories '((:induction ts-src-induct) acl2::s14-project-terms ts-wd-after ts-src-after
        endp car-cons cdr-cons zp (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-src-row-state-agrees-with-the-count
 (equal (ts-wv-row-after pc ell row ram tape chunks prior) (ts-src-after (ts-pr-columns pc) chunks prior))
 :hints (("Goal" :in-theory (union-theories '(ts-wv-row-after ts-wd-trained-pairs ts-src-counted-macs-end-in-the-same-physical-state)
       (theory 'minimal-theory))))))
(defun ts-src-rows-p (n row pc ell ram tape rows prior)
 (if (zp n) (endp rows)
   (and (consp rows) (unsigned-byte-p 6 row) (ts-src-windows-p (ts-pr-columns pc) pc ell row 0 (car rows) prior)
        (ts-src-rows-p (1- n) (1+ row) pc ell ram tape (cdr rows) (ts-wv-row-after pc ell row ram tape (car rows) prior)))))
(local (defthmd ts-src-one-row-supplies-its-operands-and-advances-the-source-invariant
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-src-windows-p (ts-pr-columns pc) pc ell row 0 chunks prior))
   (and (ts-pair-input-windows-p (ts-pr-columns pc) pc ell row 0 chunks prior ram tape)
        (ts-src-input-vector-agrees-p pc (ts-wv-row-after pc ell row ram tape chunks prior) ram tape)))
 :hints (("Goal" :use ((:instance ts-src-all-macs-in-a-trained-row-retain-and-read-the-original-vector (column 0) (n (ts-pr-columns pc))))
    :in-theory (union-theories '(ts-src-row-state-agrees-with-the-count) (theory 'minimal-theory))))))
(defthmd ts-src-all-trained-rows-get-their-operands-from-the-one-original-input-vector
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (ts-src-rows-p n row pc ell ram tape rows prior))
   (ts-pair-rows-p n row pc ell ram tape rows prior))
 :hints (("Goal" :induct (ts-wv-after n row pc ell ram tape rows prior)
   :in-theory (union-theories '((:induction ts-wv-after) ts-src-rows-p ts-pair-rows-p zp endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-src-one-row-supplies-its-operands-and-advances-the-source-invariant (chunks (car rows))))
    :expand ((ts-src-rows-p n row pc ell ram tape rows prior) (ts-pair-rows-p n row pc ell ram tape rows prior))
    :in-theory (union-theories '(zp endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-src-both-complete-output-projections-follow-from-one-matching-source-vector
 (let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
  (implies (and (ts-pr-program-input-p pc ell ram tape)
           (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior)
           (ts-src-input-vector-agrees-p pc cleared ram tape)
           (ts-src-rows-p 64 0 pc ell ram tape rows cleared) (ts-pr-complete-p 64 0 pc scales products))
    (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)))
 :hints (("Goal" :use (ts-pair-the-complete-output-projections-match-the-program-from-source-ram-and-immutable-weights
      (:instance ts-src-all-trained-rows-get-their-operands-from-the-one-original-input-vector (n 64) (row 0) (prior (ts-sscan-finish 64 clears prior))))
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
