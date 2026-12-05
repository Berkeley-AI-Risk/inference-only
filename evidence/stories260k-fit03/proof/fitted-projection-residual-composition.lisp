(in-package "SV")
(include-book "fitted-projection-entry-fault-flags" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

; The residual reads the original X vector after the output projection.
; Follow each addressed X cell through the same clock history as the product.
(defconst *ts-px-sites* '(53 54 55 56 84 85 86 87))
(local (defthmd ts-px-sites-do-not-write-the-residual-input
 (implies (member-equal pc *ts-px-sites*) (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-x-writers*))))
 :hints (("Goal" :in-theory (enable member-equal)))))
(local (defthmd ts-px-one-clock-retains-every-residual-input-cell
 (implies (and (member-equal pc *ts-px-sites*) (ts-qn-bits-p p) (unsigned-byte-p 6 probe)
    (equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) pc))
  (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-px-sites-do-not-write-the-residual-input ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-px-count (n) (if (zp n) 0 (1+ (ts-px-count (1- n))))))
(local (defthmd ts-px-bounded-window-keeps-every-x-cell
 (implies (and (member-equal pc *ts-px-sites*) (ts-wd-window-p n pc row pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-px-count n) :in-theory (union-theories '((:induction ts-px-count) ts-wd-window-p ts-mp-state-at zp)
      (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-px-one-clock-retains-every-residual-input-cell
       (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
     :expand ((ts-wd-window-p n pc row pins prior) (ts-mp-state-at n pins prior))
     :in-theory (union-theories '(ts-ow-clock-p ts-factor-clock-p ts-mp-env-at zp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-px-clear-and-clip-addresses-give-the-clock-controls
 (implies (ts-ps-window-p n pc row pins prior) (ts-wd-window-p n pc row pins prior))
 :hints (("Goal" :induct (ts-px-count n) :in-theory (union-theories '((:induction ts-px-count) ts-ps-window-p ts-wd-window-p zp)
       (theory 'minimal-theory))))))
(local (defthmd ts-px-clear-or-clip-retains-x
 (implies (and (member-equal pc *ts-px-sites*) (ts-ps-window-p n pc row pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-px-clear-and-clip-addresses-give-the-clock-controls ts-px-bounded-window-keeps-every-x-cell)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-px-induct (n row chunks prior)
 (if (zp n) (list row chunks prior)
   (ts-px-induct (1- n) (1+ row) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior)))))
(defthmd ts-px-clearing-the-output-preserves-the-original-residual-input
 (implies (and (member-equal pc *ts-px-sites*) (ts-ps-clear-rows-p n pc row chunks prior) (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-sscan-finish n chunks prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-px-induct n row chunks prior)
    :in-theory (union-theories '((:induction ts-px-induct) ts-ps-clear-rows-p ts-sscan-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-px-clear-or-clip-retains-x (n 8) (pins (car chunks))))
    :in-theory (union-theories '(ts-ps-clear-rows-p ts-sscan-finish zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-px-mac-site
 (implies (member-equal pc '(55 86)) (member-equal (ts-wd-mac pc) *ts-px-sites*))
 :hints (("Goal" :in-theory (enable ts-wd-mac member-equal)))))
(local (defthmd ts-px-a-trained-row-keeps-the-original-input
 (implies (and (member-equal pc '(55 86)) (ts-src-windows-p n pc ell row column chunks prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-src-after n chunks prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-px-induct n column chunks prior)
   :in-theory (union-theories '((:induction ts-px-induct) ts-src-windows-p ts-src-after zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-px-mac-site (:instance ts-px-bounded-window-keeps-every-x-cell
       (n 8) (pc (ts-wd-mac pc)) (pins (car chunks))))
    :expand ((:free (pc) (ts-src-windows-p n pc ell row column chunks prior)) (ts-src-after n chunks prior))
    :in-theory (union-theories '(zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-px-counted-macs-end-in-the-same-physical-state
 (equal (ts-wd-after (acl2::s14-project-terms n column weights src ell row ram rom tape) chunks prior)
        (ts-src-after n chunks prior))
 :hints (("Goal" :induct (ts-px-induct n column chunks prior)
    :in-theory (union-theories '((:induction ts-px-induct) acl2::s14-project-terms ts-wd-after ts-src-after
        endp car-cons cdr-cons zp (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-px-row-state-agrees-with-the-count
 (equal (ts-wv-row-after pc ell row ram tape chunks prior) (ts-src-after (ts-pr-columns pc) chunks prior))
 :hints (("Goal" :in-theory (union-theories '(ts-wv-row-after ts-wd-trained-pairs ts-px-counted-macs-end-in-the-same-physical-state)
       (theory 'minimal-theory))))))
(local (defthmd ts-px-scheduled-row-keeps-x
 (implies (and (member-equal pc '(55 86)) (ts-src-windows-p (ts-pr-columns pc) pc ell row 0 chunks prior) (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-wv-row-after pc ell row ram tape chunks prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-px-a-trained-row-keeps-the-original-input (n (ts-pr-columns pc)) (column 0)))
    :in-theory (union-theories '(ts-px-row-state-agrees-with-the-count) (theory 'minimal-theory))))))
(defthmd ts-px-all-trained-multiply-adds-leave-the-residual-input-unchanged
 (implies (and (member-equal pc '(55 86)) (ts-src-rows-p n row pc ell ram tape rows prior) (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-wv-after n row pc ell ram tape rows prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-wv-after n row pc ell ram tape rows prior)
   :in-theory (union-theories '((:induction ts-wv-after) ts-src-rows-p ts-wv-after ts-px-scheduled-row-keeps-x zp)
      (theory 'minimal-theory)))))

(local (defthmd ts-px-divide-and-clip-sites
 (implies (member-equal pc '(55 86)) (and (member-equal pc *ts-px-sites*) (member-equal (1+ pc) *ts-px-sites*)))
 :hints (("Goal" :in-theory (enable member-equal)))))
(local (defthmd ts-px-division-clocks-preserve-x
 (implies (and (member-equal pc *ts-px-sites*) (ts-pr-division-rows-hold-p pc pins prior) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-row-replay pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-row-replay pins prior)
   :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-pr-division-rows-hold-p endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-px-one-clock-retains-every-residual-input-cell (p (car pins))))
     :in-theory (union-theories '(ts-row-replay ts-pr-division-rows-hold-p endp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-px-one-scaling-row-preserves-x
 (implies (and (ts-pr-scale-row-p pc row read hold issue digits terminal held store clips prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-pr-finish-row read hold issue digits terminal held store clips prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-px-divide-and-clip-sites
    (:instance ts-px-division-clocks-preserve-x (pins (ts-pr-division-pins read hold issue digits terminal held store)))
    (:instance ts-px-clear-or-clip-retains-x (n 8) (pc (1+ pc)) (pins clips)
     (prior (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior))))
   :in-theory (union-theories '(ts-pr-scale-row-p ts-pr-finish-row) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-px-one-scale-record-preserves-x
 (implies (and (ts-pr-record-p pc row rec prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-pr-run-record rec prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-px-one-scaling-row-preserves-x
   (read (nth 0 rec)) (hold (nth 1 rec)) (issue (nth 2 rec)) (digits (nth 3 rec)) (terminal (nth 4 rec))
   (held (nth 5 rec)) (store (nth 6 rec)) (clips (nth 7 rec))))
   :in-theory (union-theories '(ts-pr-record-p ts-pr-run-record) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-px-scaling-all-rows-leaves-the-residual-input-unchanged
 (implies (and (ts-pr-complete-p n row pc records prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-pr-after n records prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-pr-complete-p n row pc records prior)
   :in-theory (union-theories '((:induction ts-pr-complete-p) ts-pr-complete-p ts-pr-after zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-px-one-scale-record-preserves-x (rec (car records))))
   :in-theory (union-theories '(ts-pr-complete-p ts-pr-after zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-px-first-division
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (equal (ts-body-state env) (list 1 0 pc 0 0 0 0 ell pos limit))
       (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env) (ts-div-safe-flags-p env))
  (and (ts-ds-domain pc 0 ell pos limit) (ts-ds-aligned-p pc 0 0 ell pos limit env)))
 :hints (("Goal" :in-theory (union-theories '(ts-ds-domain ts-ds-aligned-p ts-ds-coordinate ts-mc-site-p (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-px-all-three-windows
 (let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared)))
  (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 (ts-wv-clear-pc pc) clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products))
   (and (ts-ps-clear-rows-p 64 clear 0 clears prior) (ts-src-rows-p 64 0 pc ell ram tape rows cleared)
        (ts-pr-complete-p 64 0 pc scales products))))
 :hints (("Goal" :use ((:instance ts-cl-one-clear-entry-initializes-all-rows-and-establishes-the-matrix-entry
           (chunks clears) (next (ts-ms-row-pin rows (ts-sc-pin scales next))))
     (:instance ts-ms-one-matrix-entry-determines-every-mac-and-the-first-division-clock (next (ts-sc-pin scales next)) (prior (ts-sscan-finish 64 clears prior)))
     (:instance ts-fp-initial-safe-flags-hold-at-the-first-scaling-division (next (ts-sc-pin scales next)))
     (:instance ts-px-first-division (env (ts-qn-env (ts-sc-pin scales next) (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior)))))
     (:instance ts-sc-every-trained-scaling-row-and-the-residual-entry-follow-from-one-division-entry (records scales) (prior (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior)))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-px-clear-member
 (implies (member-equal pc '(55 86)) (member-equal (ts-wv-clear-pc pc) *ts-px-sites*))
 :hints (("Goal" :in-theory (enable ts-wv-clear-pc member-equal)))))
(defthmd ts-px-each-residual-input-survives-the-entire-trained-projection
 (let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared)))
  (implies (and (unsigned-byte-p 6 probe) (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 (ts-wv-clear-pc pc) clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products))) (equal (ts-x-word probe (ts-pr-after 64 scales products)) (ts-x-word probe prior))))
 :hints (("Goal" :use (ts-px-all-three-windows ts-px-clear-member
   (:instance ts-px-clearing-the-output-preserves-the-original-residual-input (n 64) (row 0) (pc (ts-wv-clear-pc pc)) (chunks clears))
   (:instance ts-px-all-trained-multiply-adds-leave-the-residual-input-unchanged (n 64) (row 0) (prior (ts-sscan-finish 64 clears prior)))
   (:instance ts-px-scaling-all-rows-leaves-the-residual-input-unchanged (n 64) (row 0) (records scales) (prior (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior)))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-px-projection-does-not-write-the-model-x-bank
 (acl2::s14-plan-does-not-write-bank (acl2::tp-project weights src :out 64 cols 512 ell pos) :x)
 :hints (("Goal" :in-theory (enable acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank acl2::tp-project acl2::tp-block)))))
(defthmd ts-px-the-executable-projection-retains-the-original-model-residual-input
 (equal (acl2::tp-read (list :x probe) (ts-pr-program-output pc ell pos ram tape) (acl2::stories260k-fixed-rom) tape)
        (acl2::tp-read (list :x probe) ram (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :use ((:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
    (acl2::addr (list :x probe)) (acl2::plan (acl2::tp-project (ts-pr-weights pc) (ts-pr-input-bank pc) :out 64 (ts-pr-columns pc) 512 ell pos))
    (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(ts-pr-program-output ts-px-projection-does-not-write-the-model-x-bank car-cons cdr-cons (:e member-equal)
        (:e member-eq) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-px-matching-x-probe
 (let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared)) (after (ts-pr-after 64 scales products)) (model (ts-pr-program-output pc ell pos ram tape)))
  (implies (and (ts-ref-x-ram-agrees-p prior ram tape) (unsigned-byte-p 6 probe) (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 (ts-wv-clear-pc pc) clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products)))
   (and (unsigned-byte-p 16 (ts-x-word probe after)) (equal (logext 16 (ts-x-word probe after))
          (acl2::tp-read (list :x probe) model (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use (ts-ref-x-ram-agrees-p-necc ts-px-each-residual-input-survives-the-entire-trained-projection
     ts-px-the-executable-projection-retains-the-original-model-residual-input)
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-px-both-residual-input-banks-match-at-the-end-of-the-trained-projection
 (let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared)) (after (ts-pr-after 64 scales products)) (model (ts-pr-program-output pc ell pos ram tape)))
  (implies (and (ts-pr-program-input-p pc ell ram tape) (ts-ref-x-ram-agrees-p prior ram tape) (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 (ts-wv-clear-pc pc) clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products)))
   (and (ts-ref-x-ram-agrees-p after model tape) (ts-pv-output-agrees-p after model tape)
        (ts-pc-aligned-p (+ 2 pc) 0 0 ell pos limit (ts-qn-env next after)))))
 :hints (("Goal" :use (ts-fp-one-safe-projection-entry-executes-the-trained-output-block-and-reaches-the-residual
        (:instance ts-px-matching-x-probe (probe (ts-ref-x-ram-agrees-p-witness (ts-pr-after 64 scales (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior))) (ts-pr-program-output pc ell pos ram tape) tape))))
     :expand ((ts-ref-x-ram-agrees-p (ts-pr-after 64 scales (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior))) (ts-pr-program-output pc ell pos ram tape) tape))
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-px-residual-site
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit))
    (and (member-equal (+ 2 pc) '(57 88)) (ts-pc-site-p (+ 2 pc) 0 ell pos limit)))
 :hints (("Goal" :in-theory (enable ts-mc-site-p ts-pc-site-p member-equal)))))
(defthmd ts-px-a-complete-trained-output-projection-and-residual-match-the-executable-layer
 (let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (block (acl2::s14-residual-block ell pos))
        (out (acl2::tp-run-block (acl2::tp-count block) block (ts-pr-program-output pc ell pos ram tape) (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-pr-program-input-p pc ell ram tape) (ts-ref-x-ram-agrees-p prior ram tape)
       (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales (ts-pc-next-pin records q)))) prior))
       (ts-ms-live 64 (ts-wv-clear-pc pc) clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products))
       (ts-pc-live-rows 64 (+ 2 pc) records scaled))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
        (ts-pc-aligned-p (1+ (+ 2 pc)) 8 63 ell pos limit (ts-qn-env q after)))))
 :hints (("Goal" :use (ts-px-residual-site
    (:instance ts-px-both-residual-input-banks-match-at-the-end-of-the-trained-projection (next (ts-pc-next-pin records q)))
    (:instance ts-pc-one-entry-executes-the-entire-corresponding-model-residual (pc (+ 2 pc)) (prior (ts-pr-after 64 scales (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior)))) (ram (ts-pr-program-output pc ell pos ram tape))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
