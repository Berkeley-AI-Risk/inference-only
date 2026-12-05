; Follow the rounded gate and up scaling writes, the opposite physical bank and both original input vectors.
(in-package "SV")
(include-book "fitted-trained-gate-up-matrices" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The nonwriting sites can be proved once, independently of the current RAM contents.
(local (defthmd ts-ff-scale-sites
 (and (implies (member-equal pc '(67 68 69 70 71 72 73 74))
        (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-fw-norm-writers*)) (not (member-equal pc *ts-ret-x-writers*))))
      (implies (member-equal pc '(67 70 71 74))
        (not (member-equal pc (ts-gw-writers (not (ts-fc-gate-bank-p pc))))))
      (implies (and (booleanp gatep) (member-equal pc '(69 73)))
        (not (member-equal pc (ts-gw-writers gatep)))))
 :hints (("Goal" :cases (gatep) :in-theory (enable booleanp ts-fc-gate-bank-p ts-gw-writers member-equal)))))
(local (defthmd ts-ff-scale-unchanged-edge
 (let ((after (ts-row-state-after prior p)))
 (implies (and (member-equal pc '(67 68 69 70 71 72 73 74)) (ts-qn-bits-p p)
               (equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) pc)
               (unsigned-byte-p 6 column))
    (and (equal (ts-x-word column after) (ts-x-word column prior))
         (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :use (ts-ff-scale-sites
         (:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell (probe column))
         (:instance ts-fw-every-instruction-outside-the-three-normalizers-preserves-all-normalized-activation-cells (probe column)))
       :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-ff-scale-count (n) (if (zp n) 0 (1+ (ts-ff-scale-count (1- n))))))

(defthmd ts-ff-scale-clear-and-clip-windows-preserve-the-opposite-bank-and-both-input-vectors
 (let ((after (ts-mp-state-at n pins prior)) (opposite (not (ts-fc-gate-bank-p pc))))
 (implies (and (member-equal pc '(67 70 71 74)) (ts-fc-window-p n pc row pins prior)
               (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
    (and (equal (ts-gw-word opposite probe after) (ts-gw-word opposite probe prior))
         (equal (ts-x-word column after) (ts-x-word column prior))
         (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :induct (ts-ff-scale-count n)
       :in-theory (union-theories '((:induction ts-ff-scale-count) ts-mp-state-at ts-fc-window-p zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-ff-scale-sites
       (:instance ts-gw-only-the-designated-instructions-can-change-a-feed-forward-cell (gatep (not (ts-fc-gate-bank-p pc)))
           (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))
       (:instance ts-ff-scale-unchanged-edge (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
      :expand ((:free (k) (ts-fc-window-p n k row pins prior)) (ts-mp-state-at n pins prior))
      :in-theory (union-theories '(ts-gw-clock-p ts-factor-clock-p ts-mp-env-at member-equal car-cons cdr-cons endp booleanp
            (:e member-equal) (:e unsigned-byte-p) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-ff-scale-the-divide-clocks-preserve-every-gate-up-residual-and-normalized-cell
 (let ((after (ts-row-replay pins prior)))
 (implies (and (member-equal pc '(69 73)) (ts-pr-division-rows-hold-p pc pins prior)
               (booleanp gatep) (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
   (and (equal (ts-gw-word gatep probe after) (ts-gw-word gatep probe prior))
        (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :induct (ts-row-replay pins prior)
     :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-pr-division-rows-hold-p endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-ff-scale-sites (:instance ts-ff-scale-unchanged-edge (p (car pins)))
              (:instance ts-gw-only-the-designated-instructions-can-change-a-feed-forward-cell (p (car pins))))
    :in-theory (union-theories '(ts-row-replay ts-pr-division-rows-hold-p endp member-equal car-cons cdr-cons
       (:e member-equal) (:e car) (:e cdr) (:e unsigned-byte-p) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ff-scale-divider-state
 (equal (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)
        (ts-row-replay (ts-qn-window-pins issue digits terminal held store) (ts-pr-fetch-state read hold prior)))
 :hints (("Goal" :expand ((:free (p ps st) (ts-row-replay (cons p ps) st)))
      :in-theory (union-theories '(ts-pr-division-pins ts-pr-fetch-state endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory))))))
(defun ts-ff-scale-scale-row-p (pc row read hold issue digits terminal held store clips prior)
 (let* ((division (ts-pr-division-pins read hold issue digits terminal held store))
        (start (ts-pr-fetch-state read hold prior)) (before (ts-row-replay division prior)))
   (and (member-equal pc '(69 73))
        (ts-fr-read-p pc (ts-fr-weight-bank (1- pc)) row read hold prior)
        (equal (len held) 60) (ts-fd-window-p pc issue digits terminal held store start)
        (ts-pr-division-rows-hold-p pc division prior) (equal (len clips) 8)
        (ts-fc-window-p 8 (1+ pc) row clips before))))
(defun ts-ff-scale-record-p (pc row rec prior) (ts-pr-record-call ts-ff-scale-scale-row-p (pc row) rec prior))
(local (defthmd ts-ff-scale-scaling-sites
 (implies (member-equal pc '(69 73))
   (and (member-equal (1+ pc) '(67 70 71 74))
        (equal (ts-fc-gate-bank-p (1+ pc)) (equal pc 69))))
 :hints (("Goal" :cases ((equal pc 69)) :in-theory (enable member-equal ts-fc-gate-bank-p)))))
(local (defthmd ts-ff-scale-scale-step
 (let* ((after (ts-pr-finish-row read hold issue digits terminal held store clips prior)) (gate (equal pc 69))
        (raw (ts-gw-word gate row prior)))
 (implies (and (ts-ff-scale-scale-row-p pc row read hold issue digits terminal held store clips prior)
               (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
    (and (implies (unsigned-byte-p 40 raw)
          (equal (ts-gw-word gate probe after)
           (if (equal probe row) (loghead 40 (ts-pr-reference-result raw)) (ts-gw-word gate probe prior))))
         (equal (ts-gw-word (not gate) probe after) (ts-gw-word (not gate) probe prior))
         (equal (ts-x-word column after) (ts-x-word column prior))
         (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :use (ts-ff-scale-scaling-sites
        ts-fr-the-gate-and-up-scaling-writes-come-from-the-original-physical-accumulator
        (:instance ts-ff-scale-the-divide-clocks-preserve-every-gate-up-residual-and-normalized-cell
          (gatep (equal pc 69)) (pins (ts-pr-division-pins read hold issue digits terminal held store)))
        (:instance ts-ff-scale-the-divide-clocks-preserve-every-gate-up-residual-and-normalized-cell
          (gatep (not (equal pc 69))) (pins (ts-pr-division-pins read hold issue digits terminal held store)))
        (:instance ts-ff-scale-clear-and-clip-windows-preserve-the-opposite-bank-and-both-input-vectors
          (n 8) (pc (1+ pc)) (pins clips) (prior (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior))))
       :cases ((equal pc 69))
       :in-theory (union-theories '(ts-ff-scale-scale-row-p ts-pr-finish-row ts-pr-reference-result ts-ff-scale-divider-state
            (:e booleanp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ff-scale-the-scaling-row-writes-the-rounded-saturated-dot-and-preserves-the-other-cells
 (let* ((after (ts-pr-run-record rec prior)) (gate (equal pc 69)) (raw (ts-gw-word gate row prior)))
 (implies (and (ts-ff-scale-record-p pc row rec prior) (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
   (and (implies (unsigned-byte-p 40 raw)
         (equal (ts-gw-word gate probe after)
            (if (equal probe row) (loghead 40 (ts-pr-reference-result raw)) (ts-gw-word gate probe prior))))
        (equal (ts-gw-word (not gate) probe after) (ts-gw-word (not gate) probe prior))
        (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :use ((:instance ts-ff-scale-scale-step
     (read (nth 0 rec)) (hold (nth 1 rec)) (issue (nth 2 rec)) (digits (nth 3 rec))
     (terminal (nth 4 rec)) (held (nth 5 rec)) (store (nth 6 rec)) (clips (nth 7 rec))))
     :in-theory (union-theories '(ts-ff-scale-record-p ts-pr-run-record) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-ff-scale-clearing-the-bank-preserves-the-opposite-bank-and-both-original-input-vectors
 (let ((after (ts-sscan-finish n chunks prior)) (opposite (not (ts-fc-gate-bank-p pc))))
 (implies (and (member-equal pc '(67 71)) (ts-fc-clear-rows-p n pc row chunks prior)
               (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
    (and (equal (ts-gw-word opposite probe after) (ts-gw-word opposite probe prior))
         (equal (ts-x-word column after) (ts-x-word column prior))
         (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :induct (ts-fc-clear-rows-p n pc row chunks prior)
    :in-theory (union-theories '((:induction ts-fc-clear-rows-p) ts-sscan-finish ts-fc-clear-rows-p zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-ff-scale-clear-and-clip-windows-preserve-the-opposite-bank-and-both-input-vectors
                             (n 8) (pins (car chunks))))
    :in-theory (union-theories '(ts-sscan-finish ts-fc-clear-rows-p zp member-equal car-cons cdr-cons
            (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ff-scale-the-row-preserves-both-physical-input-vectors
 (let ((after (ts-sscan-finish n chunks prior)))
 (implies (and (member-equal pc '(68 72)) (ts-fq-run-p n pc ell row col chunks prior) (unsigned-byte-p 6 column))
   (and (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :induct (ts-fq-run-p n pc ell row col chunks prior)
       :in-theory (union-theories '((:induction ts-fq-run-p) ts-sscan-finish ts-fq-run-p zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-fw-gate-and-up-multiplications-preserve-the-normalized-vector-and-original-residual
             (probe column) (n 8) (pins (car chunks))))
    :in-theory (union-theories '(ts-fq-run-p ts-sscan-finish zp (:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ff-scale-the-complete-multiply-sweep-preserves-both-physical-input-vectors
 (let ((after (ts-fm-after n rows prior)))
 (implies (and (member-equal pc '(68 72)) (ts-fm-rows-p n row pc ell rows prior) (unsigned-byte-p 6 column))
   (and (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :induct (ts-fm-rows-p n row pc ell rows prior)
       :in-theory (union-theories '((:induction ts-fm-rows-p) ts-fm-after ts-fm-rows-p zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-ff-scale-the-row-preserves-both-physical-input-vectors
             (col 0) (n 64) (chunks (car rows))))
    :in-theory (union-theories '(ts-fm-rows-p ts-fm-after zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
