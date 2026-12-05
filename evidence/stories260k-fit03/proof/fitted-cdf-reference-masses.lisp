(in-package "SV")
(include-book "fitted-cdf-crossing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm ts-cdf-retention-later-mass-clocks-address-later-rows
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 11 n) (< (+ 3 (* 4 row)) n))
           (< row (ts-mass-scan-row-at n)))
  :rule-classes nil)

(defthmd ts-cdf-retention-later-mass-writes-keep-the-completed-row
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (sample (nth n pins))
         (state (ts-head-arithmetic-slot-state n pins prior)))
    (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 11 n) (< (+ 3 (* 4 row)) n) (< n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-mass-scan-contacts-at 0 best first)
                  (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane (list sample) state)
                  (ts-sampler-row-untouched-p plane row (list sample) state))))
  :hints (("Goal"
           :use (ts-mass-scan-physical-ports-follow-the-scheduled-row
                 ts-mass-scan-indexed-edge-has-live-pins
                 ts-mass-scan-timeline-arithmetic ts-cdf-retention-later-mass-clocks-address-later-rows
                 (:instance ts-sampler-aligned-base-address-selects-the-row (row (ts-mass-scan-row-at n))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-row-ready-writes ts-sampler-row-untouched-p
                                        unsigned-byte-p integer-range-p natp (:e integerp) (:e expt) (:e <)
                                        car-cons cdr-cons (:e consp) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-retention-mass-scan-suffix-preserves-the-row
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (suffix (nthcdr start pins))
         (state (ts-head-arithmetic-slot-state start pins prior)))
    (implies (and (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-mass-scan-contacts-at 0 best first)
                  (unsigned-byte-p 9 row) (natp n) (natp start)
                  (< (+ 3 (* 4 row)) start) (<= (+ start n) 2048) (<= (+ start n) (len pins))
                  (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane (take n suffix) state)
                  (ts-sampler-row-untouched-p plane row (take n suffix) state))))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) zp natp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-cdf-retention-later-mass-writes-keep-the-completed-row (n (+ start (1- n))))
                 (:instance ts-head-logit-slot-state-splits-at-a-clock
                            (left start) (right (1- n)) (pins pins) (prior prior))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix
                            (n (1- n)) (pins (nthcdr start pins))
                            (prior (ts-head-arithmetic-slot-state start pins prior)))
                 (:instance acl2::nth-of-nthcdr (acl2::n (1- n)) (acl2::m start) (acl2::x pins))
                 (:instance ts-head-logit-take-successor-splits-off-one-sample (n (1- n)) (pins (nthcdr start pins)))
                 (:instance ts-mass-scan-ready-writes-of-append
                            (first (take (1- n) (nthcdr start pins)))
                            (last (list (nth (1- n) (nthcdr start pins))))
                            (prior (ts-head-arithmetic-slot-state start pins prior)))
                 (:instance ts-mass-scan-row-untouched-of-append
                            (first (take (1- n) (nthcdr start pins)))
                            (last (list (nth (1- n) (nthcdr start pins))))
                            (prior (ts-head-arithmetic-slot-state start pins prior))))
           :in-theory (union-theories '(acl2::len-of-nthcdr (:type-prescription len)
                                        zp natp unsigned-byte-p integer-range-p fix-of-number nfix
                                        unicity-of-0 acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp acl2::take-of-zero ts-row-ready-writes ts-sampler-row-untouched-p
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd ts-cdf-retention-each-selection-edge-keeps-both-banks
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (sample (nth n pins))
         (state (ts-head-arithmetic-slot-state n pins prior)))
    (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 10 n) (< n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-cdf-clock-contacts-at 0 target first)
                  (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane (list sample) state)
                  (ts-sampler-row-untouched-p plane row (list sample) state))))
  :hints (("Goal"
           :use (ts-cdf-clock-fitted-ports-read-the-scheduled-mass-row
                 ts-mass-scan-indexed-edge-has-live-pins)
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-row-ready-writes ts-sampler-row-untouched-p
                                        unsigned-byte-p integer-range-p natp (:e integerp) (:e expt) (:e <)
                                        car-cons cdr-cons (:e consp) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-retention-selection-prefix-preserves-every-stored-mass
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
    (implies (and (unsigned-byte-p 9 row) (natp n) (<= n 1024) (<= n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-cdf-clock-contacts-at 0 target first)
                  (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane (take n pins) prior)
                  (ts-sampler-row-untouched-p plane row (take n pins) prior))))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) zp natp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-cdf-retention-each-selection-edge-keeps-both-banks (n (1- n)))
                 (:instance ts-head-logit-take-successor-splits-off-one-sample (n (1- n)))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix (n (1- n)))
                 (:instance ts-mass-scan-ready-writes-of-append
                            (first (take (1- n) pins)) (last (list (nth (1- n) pins))))
                 (:instance ts-mass-scan-row-untouched-of-append
                            (first (take (1- n) pins)) (last (list (nth (1- n) pins)))))
           :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p fix-of-number
                                        unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp acl2::take-of-zero ts-row-ready-writes ts-sampler-row-untouched-p
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd ts-cdf-retention-product-window-preserves-all-stored-masses
  (let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
    (implies (and (equal (+ k (len history)) 64) (member-equal plane '(0 1))
                  (ts-product-clock-ready-p k total word work first)
                  (ts-head-clock-uncanceled-window-p history prior pos))
             (and (ts-row-ready-writes plane history prior)
                  (ts-sampler-row-untouched-p plane row history prior))))
  :hints (("Goal" :induct (ts-product-clock-run-induction history prior pos k word total work)
           :in-theory (union-theories '((:induction ts-product-clock-run-induction) endp len
                                        car-cons cdr-cons (:e consp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((consp (cdr history)))
           :use (ts-product-clock-live-window-supplies-pins-and-next-cancellation
                 ts-product-clock-next-index-and-shift-remain-in-range
                 (:instance ts-cdf-clock-draw-product-and-selection-keep-both-mass-banks
                            (phase 7) (env (ts-row-edge-env (caar history) (cadar history) prior)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history)))
                 (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (caadr history)) (next-rx (cadadr history))))
           :expand ((len (cdr history)) (ts-row-ready-writes plane history prior)
                    (ts-sampler-row-untouched-p plane row history prior))
           :in-theory (union-theories '(ts-row-ready-writes ts-sampler-row-untouched-p
                                        ts-product-clock-ready-p ts-control-live-phase-p
                                        ts-product-clock-logtail-one-is-floor-half
                                        unsigned-byte-p integer-range-p posp natp zp endp len
                                        acl2::nfix-when-natp (:type-prescription len)
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        fix-of-number unicity-of-0 car-cons cdr-cons
                                        (:e natp) (:e bitp) (:e posp) (:e integerp) (:e consp) (:e equal)
                                        (:e <) (:e binary-+) (:e expt) (:e member-equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(endp ts-row-ready-writes ts-sampler-row-untouched-p)
                                      (theory 'minimal-theory)))))

(defthmd ts-cdf-retention-draw-edges-preserve-all-stored-masses
  (let* ((first (ts-row-edge-env rst rx prior))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx))))
         (pins (list (list rst rx) (list rotate-rst rotate-rx))))
    (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (ts-control-live-phase-p 5 t first)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) first))
                  (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) first)) (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane pins prior)
                  (ts-sampler-row-untouched-p plane row pins prior))))
  :hints (("Goal" :use ((:instance ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
                                   (next-rst rotate-rst) (next-rx rotate-rx))
                         (:instance ts-cdf-clock-draw-product-and-selection-keep-both-mass-banks
                                    (phase 5) (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-cdf-clock-draw-product-and-selection-keep-both-mass-banks
                                    (phase 6) (env (ts-row-edge-env rotate-rst rotate-rx
                                                    (ts-row-state-after prior (list rst rx))))))
           :in-theory (union-theories '(ts-row-ready-writes ts-sampler-row-untouched-p ts-control-live-phase-p
                                        member-equal car-cons cdr-cons (:e member-equal) (:e bitp) (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund ts-cdf-retained-p (plane row pins prior)
  (and (ts-row-ready-writes plane pins prior)
       (ts-sampler-row-untouched-p plane row pins prior)))

(defthmd ts-cdf-retained-of-append
  (equal (ts-cdf-retained-p plane row (append first last) prior)
         (and (ts-cdf-retained-p plane row first prior)
              (ts-cdf-retained-p plane row last (ts-row-replay first prior))))
  :hints (("Goal" :use (ts-mass-scan-ready-writes-of-append ts-mass-scan-row-untouched-of-append)
           :in-theory (union-theories '(ts-cdf-retained-p) (theory 'minimal-theory)))))

(defun ts-cdf-draw-history (rst rx rotate-rst rotate-rx)
  (list (list rst rx) (list rotate-rst rotate-rx)))

(defthmd ts-cdf-draw-history-reaches-the-product
  (equal (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior)
         (ts-row-state-after (ts-row-state-after prior (list rst rx)) (list rotate-rst rotate-rx)))
  :hints (("Goal" :in-theory (union-theories '(ts-row-replay ts-cdf-draw-history
                                              car-cons cdr-cons (:e consp)) (theory 'minimal-theory)))))

(defthmd ts-cdf-draw-initializes-a-ready-product
  (let* ((first (ts-row-edge-env rst rx prior))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx))))
         (product (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior))
         (edge (ts-row-edge-env (caar product-pins) (cadar product-pins) product))
         (total (svex-eval (ts-mass-scan-total-form) first))
         (lo (svex-eval (ts-draw-state-low) first)) (hi (svex-eval (ts-draw-state-high) first)))
    (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (ts-control-live-phase-p 5 t first) (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi) (unsigned-byte-p 40 total)
                  (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins product 0))
             (ts-product-clock-ready-p 0 total (acl2::ts-draw (list lo hi)) 0 edge)))
  :hints (("Goal"
           :use ((:instance ts-draw-two-fitted-edges-deliver-the-executable-reference-draw
                            (next-rst (caar product-pins)) (next-rx (cadar product-pins)))
                 (:instance ts-product-clock-two-draw-edges-initialize-the-product
                            (next-rst (caar product-pins)) (next-rx (cadar product-pins)))
                 (:instance ts-product-clock-window-start-is-uncanceled
                            (history product-pins) (pos 0)
                            (prior (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior)))
                 (:instance ts-product-clock-reference-draw-fits-the-word
                            (words (list (svex-eval (ts-draw-state-low) (ts-row-edge-env rst rx prior))
                                         (svex-eval (ts-draw-state-high) (ts-row-edge-env rst rx prior))))))
           :in-theory (union-theories '(ts-cdf-draw-history-reaches-the-product ts-product-clock-ready-p
                                        ts-product-clock-draw-word ts-control-live-phase-p unsigned-byte-p integer-range-p
                                        (:e expt) (:e <) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-cdf-product-and-scan-prefix (product-pins n cdf-pins)
  (append product-pins (take n cdf-pins)))

(defthmd ts-cdf-product-and-scan-preserve-the-stored-mass
  (let* ((first (ts-row-edge-env (caar product-pins) (cadar product-pins) prior))
         (cdf (ts-row-replay product-pins prior)))
    (implies (and (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins prior 0)
                  (ts-product-clock-ready-p 0 total word 0 first)
                  (unsigned-byte-p 9 row) (natp n) (<= n 1024) (<= n (len cdf-pins))
                  (ts-head-clock-uncanceled-window-p cdf-pins cdf 0) (member-equal plane '(0 1)))
             (ts-cdf-retained-p plane row (ts-cdf-product-and-scan-prefix product-pins n cdf-pins) prior)))
  :hints (("Goal"
           :use ((:instance ts-cdf-retention-product-window-preserves-all-stored-masses
                            (history product-pins) (k 0) (work 0) (pos 0))
                 (:instance ts-product-clock-initialized-window-reaches-reference-target
                            (history product-pins) (next-rst (car (nth 0 cdf-pins)))
                            (next-rx (cadr (nth 0 cdf-pins))))
                 (:instance ts-cdf-retention-selection-prefix-preserves-every-stored-mass
                            (pins cdf-pins) (prior (ts-row-replay product-pins prior))
                            (target (acl2::ts-target word total)))
                 (:instance ts-cdf-retained-of-append (first product-pins) (last (take n cdf-pins))))
           :in-theory (union-theories '(ts-cdf-retained-p ts-cdf-product-and-scan-prefix
                                        ts-cdf-clock-contacts-at ts-cdf-clock-initial-slot
                                        (:e ts-cdf-clock-phase-at) (:e ts-cdf-clock-row-at)
                                        fix-of-number unicity-of-0 (:type-prescription len) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-cdf-draw-to-read-history (rst rx rotate-rst rotate-rx product-pins n cdf-pins)
  (append (ts-cdf-draw-history rst rx rotate-rst rotate-rx)
          (ts-cdf-product-and-scan-prefix product-pins n cdf-pins)))

(defthmd ts-cdf-draw-to-read-keeps-both-banks
  (let* ((first (ts-row-edge-env rst rx prior))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx))))
         (product (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior))
         (selection (ts-row-replay product-pins product))
         (n (* 2 row)))
    (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (ts-control-live-phase-p 5 t first) (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) first))
                  (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) first))
                  (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) first))
                  (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins product 0)
                  (unsigned-byte-p 9 row) (<= n (len cdf-pins))
                  (ts-head-clock-uncanceled-window-p cdf-pins selection 0) (member-equal plane '(0 1)))
             (ts-cdf-retained-p plane row
                                (ts-cdf-draw-to-read-history rst rx rotate-rst rotate-rx product-pins n cdf-pins)
                                prior)))
  :hints (("Goal"
           :use (ts-cdf-draw-initializes-a-ready-product ts-cdf-retention-draw-edges-preserve-all-stored-masses
                 (:instance ts-cdf-product-and-scan-preserve-the-stored-mass
                            (n (* 2 row)) (prior (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior))
                            (total (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env rst rx prior)))
                            (word (acl2::ts-draw (list (svex-eval (ts-draw-state-low) (ts-row-edge-env rst rx prior))
                                                       (svex-eval (ts-draw-state-high) (ts-row-edge-env rst rx prior)))))))
           :in-theory (union-theories '(ts-cdf-draw-to-read-history ts-cdf-retained-of-append ts-cdf-retained-p
                                        ts-cdf-draw-history unsigned-byte-p integer-range-p natp
                                        (:e integerp) (:e equal) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-cdf-store-clock (row) (+ 3 (* 4 row)))
(defun ts-cdf-remaining-mass-pins (row pins)
  (let ((start (1+ (ts-cdf-store-clock row))))
    (take (- 2048 start) (nthcdr start pins))))

(defun ts-cdf-write-to-read-gap (row pins rst rx rotate-rst rotate-rx product-pins cdf-pins)
  (append (ts-cdf-remaining-mass-pins row pins)
          (ts-cdf-draw-to-read-history rst rx rotate-rst rotate-rx product-pins (* 2 row) cdf-pins)))

(fgl::def-fgl-thm ts-cdf-store-and-read-clocks-fit-their-schedules
  (implies (unsigned-byte-p 9 row)
           (let ((write (ts-cdf-store-clock row)) (read (* 2 row)))
             (and (unsigned-byte-p 11 write) (unsigned-byte-p 10 read)
                  (unsigned-byte-p 10 (1+ read))
                  (equal (ts-mass-scan-phase-at write) 4) (equal (ts-mass-scan-row-at write) row)
                  (equal (ts-cdf-clock-phase-at read) 8) (equal (ts-cdf-clock-row-at read) row)
                  (equal (ts-cdf-clock-phase-at (1+ read)) 9) (equal (ts-cdf-clock-row-at (1+ read)) row))))
  :rule-classes nil)

(defthmd ts-cdf-store-and-tail-span-the-mass-scan
  (implies (integerp k) (equal (+ (+ 1 k) (- 2048 (+ 1 k))) 2048)))

(defthmd ts-cdf-mass-tail-reaches-draw-entry
  (let ((start (1+ (ts-cdf-store-clock row))))
    (implies (and (unsigned-byte-p 9 row) (<= 2048 (len pins)))
             (equal (ts-row-replay (ts-cdf-remaining-mass-pins row pins)
                                   (ts-head-arithmetic-slot-state start pins prior))
                    (ts-head-arithmetic-slot-state 2048 pins prior))))
  :hints (("Goal"
           :use ((:instance ts-cdf-store-and-tail-span-the-mass-scan (k (ts-cdf-store-clock row)))
                 ts-cdf-store-and-read-clocks-fit-their-schedules
                 (:instance ts-head-logit-slot-state-splits-at-a-clock
                            (left (1+ (ts-cdf-store-clock row))) (right (- 2048 (1+ (ts-cdf-store-clock row)))))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix
                            (n (- 2048 (1+ (ts-cdf-store-clock row))))
                            (pins (nthcdr (1+ (ts-cdf-store-clock row)) pins))
                            (prior (ts-head-arithmetic-slot-state (1+ (ts-cdf-store-clock row)) pins prior))))
           :in-theory (union-theories '(ts-cdf-remaining-mass-pins acl2::len-of-nthcdr
                                        (:type-prescription len) unsigned-byte-p integer-range-p
                                        nfix natp fix-of-number unicity-of-0
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        (:e integerp) (:e natp) (:e equal) (:e expt) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-qualified-run-retains-each-mass-from-its-own-write-until-read
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (draw-start (ts-head-arithmetic-slot-state 2048 mass-pins entry))
         (draw-sum (ts-row-edge-env rst rx draw-start))
         (sum-state (ts-row-state-after draw-start (list rst rx)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx sum-state))
         (product-state (ts-row-state-after sum-state (list rotate-rst rotate-rx)))
         (selection (ts-row-replay product-pins product-state))
         (lo (svex-eval (ts-draw-state-low) draw-sum))
         (hi (svex-eval (ts-draw-state-high) draw-sum))
         (after-store (ts-head-arithmetic-slot-state (1+ (ts-cdf-store-clock row)) mass-pins entry))
         (gap (ts-cdf-write-to-read-gap row mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw-sum) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (len product-pins) 64)
                  (ts-head-clock-uncanceled-window-p product-pins product-state 0)
                  (unsigned-byte-p 9 row) (< (* 2 row) (len cdf-pins))
                  (ts-head-clock-uncanceled-window-p cdf-pins selection 0) (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane gap after-store)
                  (ts-sampler-row-untouched-p plane row gap after-store))))
  :hints (("Goal"
           :use (ts-cdf-store-and-read-clocks-fit-their-schedules
                 (:instance ts-cdf-store-and-tail-span-the-mass-scan (k (ts-cdf-store-clock row)))
                 (:instance ts-mass-scan-qualified-head-hands-off-row-zero-and-model-maximum
                            (next-rst (car (nth 0 mass-pins))) (next-rx (cadr (nth 0 mass-pins))))
                 (:instance ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample
                            (next-rst rst) (next-rx rx))
                 (:instance ts-draw-mass-handoff-keeps-the-core-idle-for-any-next-sample
                            (next-rst rst) (next-rx rx))
                 (:instance ts-cdf-mass-tail-reaches-draw-entry (pins mass-pins) (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-cdf-retention-mass-scan-suffix-preserves-the-row
                            (start (1+ (ts-cdf-store-clock row))) (n (- 2048 (1+ (ts-cdf-store-clock row))))
                            (best (ts-head-maximum-model-rows 512 frame 0)) (pins mass-pins) (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-cdf-draw-to-read-keeps-both-banks (prior (ts-head-arithmetic-slot-state 2048 mass-pins (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
                 (:instance ts-cdf-retained-of-append (first (ts-cdf-remaining-mass-pins row mass-pins)) (last (ts-cdf-draw-to-read-history rst rx rotate-rst rotate-rx product-pins (* 2 row) cdf-pins))
                            (prior (ts-head-arithmetic-slot-state (1+ (ts-cdf-store-clock row)) mass-pins (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-cdf-write-to-read-gap ts-cdf-retained-p ts-cdf-remaining-mass-pins
                                        ts-cdf-draw-history-reaches-the-product ts-cdf-clock-initial-slot
                                        ts-cdf-store-clock ts-control-live-phase-p unsigned-byte-p integer-range-p
                                        natp fix-of-number unicity-of-0 acl2::fold-consts-in-+
                                        associativity-of-+ commutativity-of-+
                                        (:e expt) (:e integerp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-retained-mass-arrives-at-each-output-bit
  (let* ((write-env (ts-row-edge-env (car store) (cadr store) prior))
         (mass (svex-eval (ts-probability-observed-mass) write-env))
         (read-state (ts-row-replay (cons store gap) prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after read-state (list (car read) (cadr read))))))
    (implies (and (natp bit) (< bit 40) (ts-sampler-mass-row-window-p 0 row store gap read prior)
                  (ts-sampler-mass-row-window-p 1 row store gap read prior))
             (equal (svex-eval (ts-sampler-cumulative-data-bit bit) after) (4vec-part-select bit 1 mass))))
  :hints (("Goal" :cases ((< bit 32))
           :use (ts-sampler-window-read-captures-the-physical-mass-bus-bit
                 (:instance ts-sampler-mass-row-window-requires-a-defined-word (plane 0))
                 (:instance ts-sampler-bank-offset-selects-the-mass-bit
                            (mass (svex-eval (ts-probability-observed-mass)
                                             (ts-row-edge-env (car store) (cadr store) prior)))))
           :in-theory (union-theories '(ts-sampler-row-bit-plane natp nfix fix-of-number (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-retained-mass-arrives-at-the-read-bus
  (let* ((mass (svex-eval (ts-probability-observed-mass) (ts-row-edge-env (car store) (cadr store) prior)))
         (read-state (ts-row-replay (cons store gap) prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after read-state (list (car read) (cadr read))))))
    (implies (and (natp n) (natp bit) (<= (+ bit n) 40)
                  (ts-sampler-mass-row-window-p 0 row store gap read prior)
                  (ts-sampler-mass-row-window-p 1 row store gap read prior))
             (ts-sampler-lane-list-matches-value (ts-sampler-cumulative-data-terms n bit) bit mass after)))
  :hints (("Goal" :induct (ts-sampler-cumulative-data-terms n bit)
           :in-theory (union-theories '(ts-sampler-cumulative-data-terms ts-sampler-lane-list-matches-value
                                        (:induction ts-sampler-cumulative-data-terms)
                                        zp endp natp nfix car-cons cdr-cons fix-of-number unicity-of-0
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        (:e equal) (:e consp) (:e natp) (:e integerp) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use ts-cdf-retained-mass-arrives-at-each-output-bit
           :in-theory (union-theories '(ts-sampler-cumulative-data-terms ts-sampler-lane-list-matches-value
                                        (:induction ts-sampler-cumulative-data-terms)
                                        zp endp natp nfix car-cons cdr-cons fix-of-number unicity-of-0
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        (:e equal) (:e consp) (:e natp) (:e integerp) (:e binary-+) (:e <))
                                      (theory 'minimal-theory)))))

(defthmd ts-cdf-read-word-is-the-previously-written-low-bank-payload
  (let* ((write-env (ts-row-edge-env (car store) (cadr store) prior))
         (read-state (ts-row-replay (cons store gap) prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after read-state (list (car read) (cadr read))))))
    (implies (and (ts-sampler-mass-row-window-p 0 row store gap read prior)
                  (ts-sampler-mass-row-window-p 1 row store gap read prior))
             (equal (svex-eval (ts-score-path-read-word-form) after)
                    (svex-eval (ts-sampler-write-data-form 0) write-env))))
  :hints (("Goal" :use ((:instance ts-cdf-retained-mass-arrives-at-the-read-bus (n 40) (bit 0))
                         (:instance ts-sampler-selected-mass-store-uses-both-physical-ports
                                    (plane 0) (env (ts-row-edge-env (car store) (cadr store) prior)))
                         (:instance ts-sampler-mass-row-window-requires-a-defined-word (plane 0))
                         (:instance ts-sampler-logical-mass-zero-extends-to-the-full-row-word
                                    (word (svex-eval (ts-probability-observed-mass)
                                                     (ts-row-edge-env (car store) (cadr store) prior))))
                         (:instance ts-sampler-packed-lanes-are-the-corresponding-word-slice
                                    (terms (ts-sampler-cumulative-data-terms 40 0)) (bit 0)
                                    (word (svex-eval (ts-probability-observed-mass)
                                                     (ts-row-edge-env (car store) (cadr store) prior)))
                                    (env (ts-row-edge-env next-rst next-rx
                                           (ts-row-state-after (ts-row-replay (cons store gap) prior)
                                                               (list (car read) (cadr read)))))))
           :in-theory (union-theories '(ts-score-path-read-word-form ts-sampler-mass-row-window-p
                                        ts-sampler-cumulative-data-width-is-the-requested-width
                                        (:e nfix) (:e natp) (:e integerp) (:e binary-+) (:e <) (:e equal)
                                        (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-replay-of-a-write-and-gap
  (equal (ts-row-replay (cons store gap) prior) (ts-row-replay gap (ts-row-state-after prior store)))
  :hints (("Goal" :expand ((ts-row-replay (cons store gap) prior))
           :in-theory (union-theories '(car-cons cdr-cons (:e consp)) (theory 'minimal-theory)))))

(defthmd ts-cdf-gap-replay-reaches-the-scheduled-read
  (let* ((clock (ts-cdf-store-clock row))
         (write-state (ts-head-arithmetic-slot-state clock mass-pins entry))
         (store (nth clock mass-pins))
         (draw-entry (ts-head-arithmetic-slot-state 2048 mass-pins entry))
         (product (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) draw-entry))
         (selection (ts-row-replay product-pins product))
         (gap (ts-cdf-write-to-read-gap row mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins)))
    (implies (and (unsigned-byte-p 9 row) (<= 2048 (len mass-pins)) (<= (* 2 row) (len cdf-pins)))
             (equal (ts-row-replay (cons store gap) write-state)
                    (ts-head-arithmetic-slot-state (* 2 row) cdf-pins selection))))
  :hints (("Goal"
           :use (ts-cdf-store-and-read-clocks-fit-their-schedules
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n (ts-cdf-store-clock row)) (pins mass-pins) (prior entry))
                 (:instance ts-cdf-mass-tail-reaches-draw-entry (pins mass-pins) (prior entry))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix (n (* 2 row)) (pins cdf-pins)
                            (prior (ts-row-replay product-pins
                                      (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx)
                                                     (ts-head-arithmetic-slot-state 2048 mass-pins entry))))))
           :expand ((ts-row-replay
                     (cons (nth (ts-cdf-store-clock row) mass-pins)
                           (ts-cdf-write-to-read-gap row mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
                     (ts-head-arithmetic-slot-state (ts-cdf-store-clock row) mass-pins entry)))
           :in-theory (union-theories '(ts-cdf-replay-of-a-write-and-gap ts-cdf-write-to-read-gap ts-cdf-draw-to-read-history
                                        ts-cdf-product-and-scan-prefix ts-head-logit-replay-of-appended-history
                                        unsigned-byte-p integer-range-p natp car-cons cdr-cons
                                        (:e consp) (:e expt) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-each-scheduled-read-has-the-physical-mass-write-window
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (draw-start (ts-head-arithmetic-slot-state 2048 mass-pins entry))
         (draw-sum (ts-row-edge-env rst rx draw-start))
         (sum-state (ts-row-state-after draw-start (list rst rx)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx sum-state))
         (product-state (ts-row-state-after sum-state (list rotate-rst rotate-rx)))
         (selection (ts-row-replay product-pins product-state))
         (lo (svex-eval (ts-draw-state-low) draw-sum))
         (hi (svex-eval (ts-draw-state-high) draw-sum))
         (store-clock (ts-cdf-store-clock row))
         (write-state (ts-head-arithmetic-slot-state store-clock mass-pins entry))
         (store (nth store-clock mass-pins))
         (gap (ts-cdf-write-to-read-gap row mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
         (read-clock (* 2 row))
         (read (nth read-clock cdf-pins)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw-sum) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (len product-pins) 64)
                  (ts-head-clock-uncanceled-window-p product-pins product-state 0)
                  (unsigned-byte-p 9 row) (< (* 2 row) (len cdf-pins))
                  (ts-head-clock-uncanceled-window-p cdf-pins selection 0) (member-equal plane '(0 1)))
             (ts-sampler-mass-row-window-p plane row store gap read write-state)))
  :hints (("Goal"
           :use (ts-cdf-qualified-run-retains-each-mass-from-its-own-write-until-read
                 ts-mass-scan-each-fitted-mass-write-agrees-with-the-reference-sampler
                 ts-cdf-store-and-read-clocks-fit-their-schedules
                 (:instance ts-cdf-clock-qualified-run-reads-each-row-with-the-reference-target (n (* 2 row)))
                 (:instance ts-mass-scan-every-contact-follows-the-same-qualified-head (n (ts-cdf-store-clock row)))
                 (:instance ts-cdf-gap-replay-reaches-the-scheduled-read (entry (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins
                            (n (ts-cdf-store-clock row)) (pins mass-pins) (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (n (* 2 row)) (pins cdf-pins) (prior (ts-row-replay product-pins
                                    (ts-row-state-after (ts-row-state-after (ts-head-arithmetic-slot-state 2048 mass-pins (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))) (list rst rx))
                                                        (list rotate-rst rotate-rx)))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n (ts-cdf-store-clock row)) (pins mass-pins) (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-sampler-mass-row-window-p ts-cdf-draw-history-reaches-the-product
                                        ts-head-arithmetic-slot-env ts-mass-scan-contacts-at ts-cdf-store-clock
                                        unsigned-byte-p integer-range-p natp fix-of-number unicity-of-0
                                        (:e expt) (:e integerp) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-each-cross-reads-the-executable-reference-mass
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (draw-start (ts-head-arithmetic-slot-state 2048 mass-pins entry))
         (draw-sum (ts-row-edge-env rst rx draw-start))
         (sum-state (ts-row-state-after draw-start (list rst rx)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx sum-state))
         (product-state (ts-row-state-after sum-state (list rotate-rst rotate-rx)))
         (selection (ts-row-replay product-pins product-state))
         (lo (svex-eval (ts-draw-state-low) draw-sum))
         (hi (svex-eval (ts-draw-state-high) draw-sum))
         (cross (ts-head-arithmetic-slot-env (1+ (* 2 row)) cdf-pins selection))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw-sum) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (len product-pins) 64)
                  (ts-head-clock-uncanceled-window-p product-pins product-state 0)
                  (unsigned-byte-p 9 row) (< (* 2 row) (len cdf-pins))
                  (ts-head-clock-uncanceled-window-p cdf-pins selection 0))
             (equal (svex-eval (ts-score-path-read-word-form) cross)
                    (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores) table))))
  :hints (("Goal"
           :use ((:instance ts-cdf-each-scheduled-read-has-the-physical-mass-write-window (plane 0))
                 (:instance ts-cdf-each-scheduled-read-has-the-physical-mass-write-window (plane 1))
                 (:instance ts-mass-scan-each-fitted-mass-write-agrees-with-the-reference-sampler (plane 0))
                 ts-cdf-store-and-read-clocks-fit-their-schedules
                 (:instance ts-cdf-gap-replay-reaches-the-scheduled-read (entry (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-cdf-read-word-is-the-previously-written-low-bank-payload
                            (store (nth (ts-cdf-store-clock row) mass-pins)) (gap (ts-cdf-write-to-read-gap row mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
                            (read (nth (* 2 row) cdf-pins)) (prior (ts-head-arithmetic-slot-state (ts-cdf-store-clock row) mass-pins (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                            (next-rst (car (nth (1+ (* 2 row)) cdf-pins)))
                            (next-rx (cadr (nth (1+ (* 2 row)) cdf-pins))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n (* 2 row)) (pins cdf-pins) (prior (ts-row-replay product-pins
                                    (ts-row-state-after (ts-row-state-after (ts-head-arithmetic-slot-state 2048 mass-pins (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))) (list rst rx))
                                                        (list rotate-rst rotate-rx)))))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (pins (nth (* 2 row) cdf-pins))
                            (prior (ts-head-arithmetic-slot-state (* 2 row) cdf-pins (ts-row-replay product-pins
                                    (ts-row-state-after (ts-row-state-after (ts-head-arithmetic-slot-state 2048 mass-pins (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))) (list rst rx))
                                                        (list rotate-rst rotate-rx)))))))
           :in-theory (union-theories '(ts-cdf-store-clock ts-head-arithmetic-slot-env
                                        ts-cdf-draw-history-reaches-the-product unsigned-byte-p integer-range-p
                                        natp fix-of-number unicity-of-0
                                        (:e member-equal) (:e eql) (:e expt) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
