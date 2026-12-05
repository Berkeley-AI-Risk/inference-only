; Execute all 172 trained activation rows from one entry and supply both operands to the next trained projection.
(in-package "SV")
(include-book "fitted-swiglu-row-execution" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
(local (defun ts-fi-count (n) (if (zp n) 0 (1+ (ts-fi-count (1- n))))))

(local (defthmd ts-fi-prefix-indices
 (implies (and (natp k) (posp n))
    (and (natp (1- n)) (natp (+ k (1- n))) (equal (1- (+ k n)) (+ k (1- n))) (< (+ k (1- n)) (+ k n))
         (equal (+ (1- n) k) (+ k (1- n))) (natp (+ k n))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(defthmd ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
 (implies (and (natp k) (natp n) (ts-nc-live-window-p (+ k n) pins prior))
    (ts-nc-live-window-p n (nthcdr k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fi-count n) :in-theory (union-theories '((:induction ts-fi-count) ts-nc-live-window-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-fi-prefix-indices
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ k n)) (i (+ k (1- n)))))
    :expand ((ts-nc-live-window-p n (nthcdr k pins) (ts-mp-state-at k pins prior)))
    :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-its-observations acl2::nth-of-nthcdr
      natp posp zp nfix) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-fi-records (n pins)
 (if (zp n) nil (cons (ts-fb-row-record pins) (ts-fi-records (1- n) (nthcdr 192 pins)))))
(local (defun ts-fi-row-induct (n row pins prior)
 (if (zp n) (list row pins prior) (ts-fi-row-induct (1- n) (1+ row) (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)))))
(local (defthmd ts-fi-row-arithmetic
 (implies (and (natp row) (posp n) (<= (+ row n) 172))
    (and (natp (1- n)) (natp (1+ row)) (< row 172) (unsigned-byte-p 8 row) (unsigned-byte-p 9 row)
      (<= (+ (1+ row) (1- n)) 172) (equal (+ (1+ row) (1- n)) (+ row n))
      (natp (* 192 (1- n))) (natp (* 192 n)) (<= 192 (* 192 n))
      (equal (+ 192 (* 192 (1- n))) (* 192 n))
      (implies (< 1 n) (and (< row 171) (< (1+ row) 172) (unsigned-byte-p 8 (1+ row))))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-fi-remaining-clock-count
 (implies (posp n) (and (natp (1- n)) (natp (* 192 (1- n))) (equal (+ 192 (* 192 (1- n))) (* 192 n))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(defthmd ts-fi-the-state-after-the-activation-records-is-the-state-after-the-corresponding-clocks
 (implies (natp n)
   (equal (ts-fz-finish n (ts-fi-records n pins) prior) (ts-mp-state-at (* 192 n) pins prior)))
 :hints (("Goal" :induct (ts-fi-row-induct n row pins prior)
      :in-theory (union-theories '((:induction ts-fi-row-induct) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-fi-remaining-clock-count
         (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 192) (j (* 192 (1- n)))))
      :expand ((ts-fi-records n pins) (:free (recs) (ts-fz-finish n recs prior)))
      :in-theory (union-theories '(ts-fb-the-activation-record-finishes-at-the-192nd-clock
          car-cons cdr-cons natp posp zp (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior) (:free (recs) (ts-fz-finish 0 recs prior)))
      :in-theory (union-theories '(natp zp (:e binary-*) (:e zp)) (theory 'minimal-theory)))))
(local (defthmd ts-fi-next-position-in-the-input-list
 (and (equal (ts-mp-env-at 0 (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)) (ts-mp-env-at 192 pins prior))
      (equal (ts-mp-state-at 0 pins prior) prior))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j 0) (k 192)))
      :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e natp) (:e zp) (:e equal) (:e binary-+)) (theory 'minimal-theory))))))
(defun ts-fi-entry-p (row ell pos limit pins prior)
 (and (ts-fk-start-p row ell pos limit pins prior)
      (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 0 pins prior)))))
(local (defthmd ts-fi-entry-gives-one-row
 (implies (and (posp n) (ts-fi-entry-p row ell pos limit pins prior) (ts-fz-inputs-p n row ram tape prior))
      (ts-fo-entry-p row ell pos limit pins ram tape prior))
 :hints (("Goal" :expand ((ts-fz-inputs-p n row ram tape prior)) :in-theory (e/d (ts-fo-entry-p ts-fi-entry-p posp zp)
         (ts-fz-inputs-p ts-fy-entry-p ts-fk-start-p ts-rms-ss ts-mp-env-at svex-eval)) :do-not-induct t))))
(local (defthmd ts-fi-next-entry
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior) (< row 171))
   (ts-fi-entry-p (1+ row) ell pos limit (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :use (ts-fo-an-uncancelled-row-from-entry-reaches-its-successor-and-retains-the-lookup-latch)
   :in-theory (e/d (ts-fi-entry-p ts-fo-entry-p ts-fk-start-p ts-fk-site-p ts-fk-aligned-p ts-fk-coordinate ts-fi-next-position-in-the-input-list
             unsigned-byte-p integer-range-p)
       (ts-fy-entry-p ts-rms-ss ts-mp-env-at ts-mp-state-at nthcdr svex-eval ts-body-state ts-iter-agrees-p ts-div-safe-flags-p ts-exp-matches-p
        ts-nc-live-window-p ts-fk-pc ts-fk-age (:e ts-rms-ss))) :do-not-induct t))))


(local (defthmd ts-fi-one-later-pair
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
     (unsigned-byte-p 9 later) (not (equal row later)) (ts-fy-entry-p later ram tape prior))
   (ts-fy-entry-p later ram tape (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-the-physical-row-executes-trained-swiglu-from-its-entry-on-one-pin-history (gatep t) (probe later))
     (:instance ts-fb-the-physical-row-executes-trained-swiglu-from-its-entry-on-one-pin-history (gatep nil) (probe later)))
   :in-theory (union-theories '(ts-fy-entry-p ts-fs-initial-p (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fi-index-bounds
 (implies (and (natp n) (not (zp n)) (natp base) (< row base) (<= (+ base n) 172))
  (and (unsigned-byte-p 9 base) (not (equal row base)) (< row (1+ base)) (natp (1+ base))
       (natp (1- n)) (equal (+ (1+ base) (1- n)) (+ base n))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp zp)))))
(local (defthmd ts-fi-preserve-later-inputs
 (implies (and (natp n) (natp base) (< row base) (<= (+ base n) 172)
   (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior) (ts-fz-inputs-p n base ram tape prior))
  (ts-fz-inputs-p n base ram tape (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :induct (ts-fz-inputs-p n base ram tape prior)
         :in-theory (union-theories '((:induction ts-fz-inputs-p) ts-fz-inputs-p) (theory 'minimal-theory)))
     ("Subgoal *1/2" :use (ts-fi-index-bounds (:instance ts-fi-one-later-pair (later base)))
         :do-not '(preprocess) :do-not-induct t))))
(defun ts-fi-range-p (n row ell pos limit pins ram tape prior)
 (and (posp n) (natp row) (<= (+ row n) 172) (ts-fi-entry-p row ell pos limit pins prior)
      (ts-fz-inputs-p n row ram tape prior) (ts-nc-live-window-p (* 192 n) pins prior)))
(local (defthmd ts-fi-one-reached-row
 (implies (ts-fi-range-p n row ell pos limit pins ram tape prior)
    (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
         (ts-fz-row-p row (ts-fb-row-record pins) prior)
         (ts-fk-aligned-p 192 row ell pos limit (ts-mp-env-at 192 pins prior))))
 :hints (("Goal" :use (ts-fi-row-arithmetic ts-fi-entry-gives-one-row
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 192 n)) (i 192))
       ts-fb-one-reached-row-establishes-every-control-condition-in-the-trained-arithmetic-proof
       ts-fo-an-uncancelled-row-from-entry-reaches-its-successor-and-retains-the-lookup-latch)
   :in-theory (union-theories '(ts-fi-range-p (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fi-next-range
 (implies (and (ts-fi-range-p n row ell pos limit pins ram tape prior) (< 1 n))
    (ts-fi-range-p (1- n) (1+ row) ell pos limit (nthcdr 192 pins) ram tape (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :use (ts-fi-row-arithmetic ts-fi-next-entry ts-fi-one-reached-row
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 192) (n (* 192 (1- n))))
       (:instance ts-fi-preserve-later-inputs (base (1+ row)) (n (1- n))))
   :expand ((ts-fz-inputs-p n row ram tape prior))
   :in-theory (union-theories '(ts-fi-range-p natp posp zp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-fi-final-edge
 (equal (ts-factor-rising-env (nth 191 pins) q (ts-mp-state-at 191 pins prior))
        (ts-qn-env q (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at 192 pins prior))
    :in-theory (union-theories '(ts-factor-rising-env (:e zp) (:e binary-+)) (theory 'minimal-theory))))))
(local (defthmd ts-fi-row-end-with-any-next-pins
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
    (ts-fk-aligned-p 192 row ell pos limit (ts-qn-env q (ts-mp-state-at 192 pins prior))))
 :hints (("Goal" :use (ts-fo-row-entry-and-live-clocks-supply-both-lookup-and-divider-contacts
       (:instance ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule (i 191))
       (:instance ts-fk-only-the-two-issue-clocks-need-arithmetic-contacts (i 191) (env (ts-mp-env-at 191 pins prior)))
       (:instance ts-fk-a-live-swiglu-clock-advances-the-fitted-cursor-and-keeps-the-engine-invariants
           (i 191) (p (nth 191 pins)) (prior (ts-mp-state-at 191 pins prior))))
   :in-theory (union-theories '(ts-fo-entry-p ts-fk-start-p ts-fk-source-p ts-fi-final-edge ts-factor-clock-p ts-mp-env-at
       (:e natp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fi-range-arithmetic
 (implies (ts-fi-range-p n row ell pos limit pins ram tape prior)
   (and (posp n) (implies (not (equal n 1))
     (and (< 1 n) (not (zp n)) (natp (* 192 (1- n))) (equal (+ 192 (* 192 (1- n))) (* 192 n))
       (equal (+ -1 (1+ row) (1- n)) (+ -1 row n))))))
 :hints (("Goal" :in-theory (e/d (ts-fi-range-p posp natp zp)
    (ts-fi-entry-p ts-nc-live-window-p ts-fz-inputs-p))))))
(local (defthmd ts-fi-one-record
 (iff (ts-fz-rows-p 1 row (ts-fi-records 1 pins) prior) (ts-fz-row-p row (ts-fb-row-record pins) prior))
 :hints (("Goal" :expand ((ts-fi-records 1 pins) (:free (ps) (ts-fi-records 0 ps))
       (:free (recs) (ts-fz-rows-p 1 row recs prior)) (:free (r recs st) (ts-fz-rows-p 0 r recs st)))
       :in-theory (union-theories '(car-cons cdr-cons
    (:e consp) (:e zp) (:e endp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-fi-first-index
 (implies (ts-fi-range-p n row ell pos limit pins ram tape prior)
    (and (equal (+ -1 row 1) row) (implies (equal n 1) (equal (+ -1 row n) row))))
 :hints (("Goal" :in-theory (e/d (ts-fi-range-p natp) (ts-fi-entry-p ts-fz-inputs-p ts-nc-live-window-p))))))
(defthmd ts-fi-a-single-entry-determines-the-control-and-arithmetic-history-of-every-activation-row
 (implies (ts-fi-range-p n row ell pos limit pins ram tape prior)
   (and (ts-fz-rows-p n row (ts-fi-records n pins) prior)
     (ts-fk-aligned-p 192 (+ -1 row n) ell pos limit (ts-qn-env q (ts-mp-state-at (* 192 n) pins prior)))))
 :hints (("Goal" :induct (ts-fi-row-induct n row pins prior)
     :in-theory (union-theories '((:induction ts-fi-row-induct) zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((equal n 1)) :use (ts-fi-first-index ts-fi-next-range ts-fi-range-arithmetic ts-fi-one-reached-row
       ts-fi-row-end-with-any-next-pins (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (j (* 192 (1- n))) (k 192)))
    :expand ((ts-fi-records n pins) (:free (recs) (ts-fz-rows-p n row recs prior)))
    :in-theory (union-theories '(ts-fi-one-record ts-fb-the-activation-record-finishes-at-the-192nd-clock car-cons cdr-cons
       (:e natp) (:e equal) (:e zp) (:e binary-*) (:e binary-+) (:e consp) (:e endp) zp posp)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use (ts-fi-range-arithmetic) :in-theory (union-theories '(posp zp) (theory 'minimal-theory)))))
(defthmd ts-fi-one-layer-of-33024-activation-clocks-reaches-the-output-projection
 (let ((ram38 (ts-fj-layer-state 38 ell pos ram tape)) (ram39 (ts-fj-layer-state 39 ell pos ram tape))
       (after (ts-mp-state-at 33024 pins prior)))
 (implies (and (ts-fi-entry-p 0 ell pos limit pins prior) (ts-nc-live-window-p 33024 pins prior)
     (ts-fz-inputs-p 172 0 ram38 tape prior) (ts-ref-x-ram-agrees-p prior ram38 tape))
    (and (ts-src-input-vector-agrees-p 86 after ram39 tape) (ts-ref-x-ram-agrees-p after ram39 tape)
         (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env q after)) (ts-fp-safe-p after))))
 :hints (("Goal" :use ((:instance ts-fi-a-single-entry-determines-the-control-and-arithmetic-history-of-every-activation-row
         (n 172) (row 0) (ram (ts-fj-layer-state 38 ell pos ram tape)))
       (:instance ts-fi-the-state-after-the-activation-records-is-the-state-after-the-corresponding-clocks (n 172))
       (:instance ts-fj-the-original-residual-and-completed-gates-supply-both-inputs-to-the-last-projection (gates (ts-fi-records 172 pins))))
   :in-theory (union-theories '(ts-fi-range-p ts-fk-aligned-p ts-fk-coordinate ts-mc-aligned-p ts-mc-coordinate
       ts-fp-the-safe-flag-predicate-reads-only-prior-registers (:e natp) (:e posp) (:e zp) (:e equal) (:e <) (:e binary-+) (:e binary-*))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-fi-the-fifth-layer-activation-on-one-trace-through-sampling-commits-the-trained-token
 (let* ((rom (acl2::stories260k-fixed-rom)) (entry (ts-fj-layer-state 38 4 pos ram tape))
        (before (ts-fj-layer-state 39 4 pos ram tape)) (activated (ts-mp-state-at 33024 pins prior))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-fi-entry-p 0 4 pos pos pins prior) (ts-nc-live-window-p 33024 pins prior) (ts-fz-inputs-p 172 0 entry tape prior)
     (ts-ref-x-ram-agrees-p prior entry tape)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-fi-one-layer-of-33024-activation-clocks-reaches-the-output-projection
      (ell 4) (limit pos) (q (ts-ms-pin zeros (ts-ms-row-pin rows (ts-sc-pin scales (ts-pc-next-pin records (nth 0 clear)))))))
    (:instance ts-pe-the-final-trained-output-projection-through-sampling-commits-the-reference-token (prior (ts-mp-state-at 33024 pins prior))))
    :in-theory (union-theories '(ts-fj-layer-state) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
