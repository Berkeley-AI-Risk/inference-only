; Check both output-memory planes across the 64 residual additions and stores.
(in-package "SV")
(include-book "fitted-residual-addition" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Only six projection instructions can write either physical RAM plane.
(defconst *ts-proj-writers* '(53 54 56 84 85 87))
(defun ts-pv-raw (high next) (ts-add-reg (ts-add-out-path high "ram_MEM") next))
(defun ts-pv-selector (high) (ts-head-activation-argument 1 (ts-pv-raw high t)))
(defun ts-pv-enable (high) (ts-head-activation-argument 0 (ts-pv-selector high)))
(defun ts-pv-update (high) (ts-head-activation-argument 1 (ts-pv-selector high)))
(defun ts-pv-form (high)
 (svex-call 'concat (list 16384 (svex-call '?* (list (ts-pv-enable high) (ts-pv-update high) (ts-pv-raw high nil))) 0)))
(local (defthmd ts-pv-physical-write-shape
 (implies (booleanp high) (equal (svex-eval (ts-pv-raw high t) env) (svex-eval (ts-pv-form high) env)))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp (:e ts-pv-raw) (:e ts-pv-form) (:e equal)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))
(defun ts-pv-guarded-enable (high)
 (ts-qd-selected (ts-ret-inactive *ts-proj-writers*) (ts-pv-enable high)))
(ts-factor-compare (ts-pv-guarded-enable nil) (ts-sscan-zero) ts-pv-other-instructions-do-not-write-the-low-projection-plane)
(ts-factor-compare (ts-pv-guarded-enable t) (ts-sscan-zero) ts-pv-other-instructions-do-not-write-the-high-projection-plane)

(local (defthmd ts-pv-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-pv-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-pv-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-pv-known-equality ts-pv-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))


(local (defthmd ts-pv-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-pv-reached-nonwriter
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
  (implies (and (integer-listp writers) (unsigned-byte-p 8 pc) (not (member-equal pc writers)))
     (equal (svex-eval (ts-ret-inactive writers) env) 1)))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-inactive ts-pv-sites-equality ts-pv-known-equality
      ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-pv-bitand ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pv-inactive-write-selects-storage
 (implies (equal (svex-eval form env) 0)
   (equal (svex-eval (svex-call '?* (list form yes no)) env) (svex-eval no env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 4vec-? 3vec-?*)))))

(local (defthmd ts-pv-nonwriter-keeps-the-entire-bank
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
  (implies (and (booleanp high) (unsigned-byte-p 8 pc) (not (member-equal pc *ts-proj-writers*)))
    (equal (svex-eval (ts-pv-raw high t) env) (4vec-concat 16384 (svex-eval (ts-pv-raw high nil) env) 0))))
 :hints (("Goal" :cases (high) :use (ts-pv-other-instructions-do-not-write-the-low-projection-plane
        ts-pv-other-instructions-do-not-write-the-high-projection-plane ts-pv-physical-write-shape
        (:instance ts-probability-true-guard-selects-the-expression (en (ts-ret-inactive *ts-proj-writers*)) (rhs (ts-pv-enable high))))
   :in-theory (union-theories '(booleanp ts-pv-form ts-pv-guarded-enable ts-sscan-zero ts-qd-selected ts-pv-reached-nonwriter
        ts-pv-inactive-write-selects-storage ts-row-eval-constant-width-concat ts-row-eval-of-integer
        (:e integer-listp) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-pv-plane-ignores-upper-framing
  (implies (unsigned-byte-p 6 row)
   (equal (4vec-part-select (* 32 row) 32 (4vec-concat 16384 word 0)) (4vec-part-select (* 32 row) 32 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-pv-ram-binding
 (implies (booleanp high) (equal (svex-eval (ts-add-bank high) (ts-qn-env p prior))
                (svex-env-lookup (s14-public-register-key (ts-add-out-path high "ram_MEM")) prior)))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp ts-add-bank ts-add-reg ts-add-out-path
    ts-qn-env ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
    svex-env-lookup-of-append svar-fix-when-svar-p (:e ts-machine-tables) (:e s14-public-register-key)
    (:e svex-env-boundp) (:e svar-fix) (:e svar-p) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-pv-nonwriter-keeps-the-original-projection-lanes
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe) (booleanp high) (unsigned-byte-p 8 pc) (not (member-equal pc *ts-proj-writers*)))
    (equal (ts-addr-plane-word high probe (ts-row-state-after prior p)) (ts-addr-plane-word high probe prior))))
 :hints (("Goal" :use ((:instance ts-pv-nonwriter-keeps-the-entire-bank (env (ts-qn-env p prior)))
       (:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-add-out-path high "ram_MEM")) (rst (car p)) (rx (cadr p)))
       (:instance ts-pv-plane-ignores-upper-framing (row probe) (word (svex-eval (ts-pv-raw high nil) (ts-qn-env p prior))))
       ts-pv-ram-binding)
   :in-theory (union-theories '(ts-addr-plane-word ts-add-reg ts-pv-raw ts-add-bank ts-qn-env ts-qn-bits-p ts-row-state-after
             car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pv-only-the-six-projection-writers-can-change-an-output-cell
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe) (unsigned-byte-p 8 pc) (not (member-equal pc *ts-proj-writers*)))
    (equal (ts-addr-projection-word probe (ts-row-state-after prior p)) (ts-addr-projection-word probe prior))))
 :hints (("Goal" :use ((:instance ts-pv-nonwriter-keeps-the-original-projection-lanes (high nil))
                       (:instance ts-pv-nonwriter-keeps-the-original-projection-lanes (high t)))
  :in-theory (union-theories '(ts-addr-projection-word (:e booleanp) (:e equal)) (theory 'minimal-theory)))))

; Check one update against the reference while retaining its other inputs.
(local (defun ts-pv-count (n) (if (zp n) 0 (1+ (ts-pv-count (1- n))))))

(local (defthmd ts-pv-both-eight-clock-adds-hold-every-projection-word
 (implies (and (member-equal pc '(57 88)) (ts-ssm-window-p n pc pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-addr-projection-word probe (ts-mp-state-at n pins prior)) (ts-addr-projection-word probe prior)))
 :hints (("Goal" :induct (ts-pv-count n) :in-theory (union-theories '((:induction ts-pv-count)
     ts-ssm-window-p ts-mp-state-at ts-factor-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-pv-only-the-six-projection-writers-can-change-an-output-cell
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-ssm-window-p ts-factor-clock-p ts-mp-env-at ts-mp-state-at member-equal
        (:e unsigned-byte-p) (:e member-equal) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pv-both-eight-clock-stores-hold-every-projection-word
 (implies (and (member-equal pc '(58 89)) (ts-rw-window-p n pc row pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-addr-projection-word probe (ts-mp-state-at n pins prior)) (ts-addr-projection-word probe prior)))
 :hints (("Goal" :induct (ts-pv-count n) :in-theory (union-theories '((:induction ts-pv-count)
     ts-rw-window-p ts-mp-state-at ts-factor-clock-p ts-rw-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-pv-only-the-six-projection-writers-can-change-an-output-cell
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-rw-window-p ts-rw-clock-p ts-factor-clock-p ts-mp-env-at ts-mp-state-at member-equal
        (:e unsigned-byte-p) (:e member-equal) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pv-adjacent
 (implies (member-equal pc '(57 88)) (member-equal (1+ pc) '(58 89))) :hints (("Goal" :in-theory (enable member-equal)))))
(defthmd ts-pv-any-residual-row-preserves-the-entire-original-projection
 (implies (and (ts-ap-row-p pc row adds clips prior) (unsigned-byte-p 6 probe))
    (equal (ts-addr-projection-word probe (ts-ap-after-row adds clips prior)) (ts-addr-projection-word probe prior)))
 :hints (("Goal" :use ((:instance ts-pv-both-eight-clock-adds-hold-every-projection-word (n 8) (pins adds))
       (:instance ts-pv-both-eight-clock-stores-hold-every-projection-word (n 8) (pc (1+ pc)) (pins clips) (prior (ts-mp-state-at 8 adds prior))))
   :in-theory (union-theories '(ts-ap-after-row ts-ap-row-p ts-ap-window-p ts-pv-adjacent) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun-sk ts-pv-output-agrees-p (prior ram tape)
 (forall probe
  (implies (unsigned-byte-p 6 probe)
   (let ((word (ts-addr-projection-word probe prior)))
    (and (unsigned-byte-p 40 word)
         (equal (logext 40 word) (acl2::tp-read (list :out probe) ram (acl2::stories260k-fixed-rom) tape)))))))
(defun ts-pv-reference-step (row ell pos ram tape)
 (acl2::s14-residual-run 1 row ell pos ram (acl2::stories260k-fixed-rom) tape))
(defun ts-pv-output-witness (adds clips prior row ell pos ram tape)
 (ts-pv-output-agrees-p-witness (ts-ap-after-row adds clips prior) (ts-pv-reference-step row ell pos ram tape) tape))
(local (defthmd ts-pv-reference-leaves-every-output-word
 (implies (and (unsigned-byte-p 6 probe) (unsigned-byte-p 6 row))
   (equal (acl2::tp-read (list :out probe) (ts-pv-reference-step row ell pos ram tape) (acl2::stories260k-fixed-rom) tape)
          (acl2::tp-read (list :out probe) ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use ((:instance acl2::s14-residual-rows-saturate-precisely-the-coordinates-they-visit
              (acl2::n 1) (acl2::i row) (acl2::q probe) (acl2::ell ell) (acl2::pos pos)
              (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(ts-pv-reference-step unsigned-byte-p integer-range-p natp (:e expt) (:e natp) (:e <))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pv-one-probe-after-the-row
 (let* ((after (ts-ap-after-row adds clips prior)) (out (ts-pv-reference-step row ell pos ram tape))
        (x (ts-x-word probe after)) (y (ts-addr-projection-word probe after)))
 (implies (and (ts-ap-row-p pc row adds clips prior) (ts-ref-x-ram-agrees-p prior ram tape) (ts-pv-output-agrees-p prior ram tape)
               (unsigned-byte-p 6 probe))
      (and (unsigned-byte-p 16 x) (equal (logext 16 x) (acl2::tp-read (list :x probe) out (acl2::stories260k-fixed-rom) tape))
           (unsigned-byte-p 40 y) (equal (logext 40 y) (acl2::tp-read (list :out probe) out (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use (ts-ap-the-physical-residual-row-refines-the-original-trained-program
       (:instance ts-pv-output-agrees-p-necc (probe row)) ts-pv-output-agrees-p-necc
       ts-pv-reference-leaves-every-output-word ts-pv-any-residual-row-preserves-the-entire-original-projection)
   :in-theory (union-theories '(ts-pv-reference-step ts-ap-row-p ts-ap-window-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pv-a-fitted-row-retains-the-model-projection-and-establishes-the-updated-residual-vector
 (implies (and (ts-ap-row-p pc row adds clips prior) (ts-ref-x-ram-agrees-p prior ram tape) (ts-pv-output-agrees-p prior ram tape))
    (let ((after (ts-ap-after-row adds clips prior)) (out (ts-pv-reference-step row ell pos ram tape)))
      (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape))))
 :hints (("Goal" :use ((:instance ts-pv-one-probe-after-the-row
            (probe (ts-ref-x-ram-agrees-p-witness (ts-ap-after-row adds clips prior) (ts-pv-reference-step row ell pos ram tape) tape)))
       (:instance ts-pv-one-probe-after-the-row (probe (ts-pv-output-witness adds clips prior row ell pos ram tape))))
   :expand ((ts-ref-x-ram-agrees-p (ts-ap-after-row adds clips prior) (ts-pv-reference-step row ell pos ram tape) tape)
            (ts-pv-output-agrees-p (ts-ap-after-row adds clips prior) (ts-pv-reference-step row ell pos ram tape) tape))
   :in-theory (union-theories '(ts-pv-output-witness) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Run both models over the whole residual block in program order.
(defun ts-pv-rows-p (n row pc records prior)
 (if (zp n) (endp records)
   (let* ((rec (car records)) (adds (car rec)) (clips (cadr rec)) (after (ts-ap-after-row adds clips prior)))
     (and (consp records) (ts-ap-row-p pc row adds clips prior)
          (ts-pv-rows-p (1- n) (1+ row) pc (cdr records) after)))))
(defun ts-pv-after (n records prior)
 (if (zp n) prior
   (ts-pv-after (1- n) (cdr records) (ts-ap-after-row (caar records) (cadar records) prior))))
(local (defun ts-pv-walk (n row records prior ram ell pos tape)
 (if (zp n) (list row records prior ram ell pos tape)
    (ts-pv-walk (1- n) (1+ row) (cdr records) (ts-ap-after-row (caar records) (cadar records) prior)
                (ts-pv-reference-step row ell pos ram tape) ell pos tape))))
(local (defthmd ts-pv-one-reference-row-is-two-instructions
 (equal (ts-pv-reference-step row ell pos ram tape)
   (acl2::s14-reference-span 2 (* 2 row) (acl2::s14-residual-block ell pos) ram (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :expand ((acl2::s14-residual-run 1 row ell pos ram (acl2::stories260k-fixed-rom) tape)
   (:free (i r) (acl2::s14-residual-run 0 i ell pos r (acl2::stories260k-fixed-rom) tape)))
   :in-theory (union-theories '(ts-pv-reference-step (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd ts-pv-reference-executes-one-row-before-the-tail
 (implies (posp n)
 (equal (acl2::s14-residual-run n row ell pos ram (acl2::stories260k-fixed-rom) tape)
   (acl2::s14-residual-run (1- n) (1+ row) ell pos (ts-pv-reference-step row ell pos ram tape) (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :expand ((acl2::s14-residual-run n row ell pos ram (acl2::stories260k-fixed-rom) tape))
   :in-theory (union-theories '(ts-pv-one-reference-row-is-two-instructions zp posp) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd ts-pv-the-fitted-residual-loop-refines-the-executable-program-for-every-row
 (let ((after (ts-pv-after n records prior)) (next (acl2::s14-residual-run n row ell pos ram (acl2::stories260k-fixed-rom) tape)))
 (implies (and (natp n) (ts-pv-rows-p n row pc records prior) (ts-ref-x-ram-agrees-p prior ram tape) (ts-pv-output-agrees-p prior ram tape))
   (and (ts-ref-x-ram-agrees-p after next tape) (ts-pv-output-agrees-p after next tape))))
 :hints (("Goal" :induct (ts-pv-walk n row records prior ram ell pos tape)
    :in-theory (union-theories '((:induction ts-pv-walk) zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-pv-reference-executes-one-row-before-the-tail
       (:instance ts-pv-a-fitted-row-retains-the-model-projection-and-establishes-the-updated-residual-vector
           (adds (caar records)) (clips (cadar records))))
     :expand ((ts-pv-rows-p n row pc records prior) (ts-pv-after n records prior))
     :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-pv-after 0 records prior) (acl2::s14-residual-run 0 row ell pos ram (acl2::stories260k-fixed-rom) tape))
      :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)))))
(local (defthmd ts-pv-all-reference-rows-are-the-original-transformer-block
 (let* ((rom (acl2::stories260k-fixed-rom)) (b (acl2::s14-residual-block ell pos)))
    (equal (acl2::s14-residual-run 64 0 ell pos ram rom tape) (acl2::tp-run-block (acl2::tp-count b) b ram rom tape)))
 :hints (("Goal" :use ((:instance acl2::s14-layer-has-two-identical-residual-blocks (acl2::ell ell) (acl2::pos pos))
       (:instance acl2::s14-reference-residual-span-equals-ordered-rows (acl2::n 64) (acl2::i 0) (acl2::ell ell) (acl2::pos pos)
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(acl2::s14-reference-span-is-the-m1-block-suffix (:e natp) (:e binary-*) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pv-all-sixty-four-physical-residuals-match-the-original-transformer-block
 (let* ((rom (acl2::stories260k-fixed-rom)) (b (acl2::s14-residual-block ell pos))
        (next (acl2::tp-run-block (acl2::tp-count b) b ram rom tape)) (after (ts-pv-after 64 records prior)))
 (implies (and (ts-pv-rows-p 64 0 pc records prior) (ts-ref-x-ram-agrees-p prior ram tape) (ts-pv-output-agrees-p prior ram tape))
   (and (ts-ref-x-ram-agrees-p after next tape) (ts-pv-output-agrees-p after next tape))))
 :hints (("Goal" :use ((:instance ts-pv-the-fitted-residual-loop-refines-the-executable-program-for-every-row (n 64) (row 0))
               ts-pv-all-reference-rows-are-the-original-transformer-block)
      :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
