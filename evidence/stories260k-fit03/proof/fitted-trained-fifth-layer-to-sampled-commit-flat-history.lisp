; Join 690,146 original fit03 clocks from the last attention projection through the trained temperature-one tape write.
(in-package "SV")
(include-book "fitted-trained-vocabulary-and-sampler-flat-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-fin-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-fin-root-layout
 (equal (ts-rad-window-pins (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins) (ts-fb-ticks 101 554 pins) (nth 655 pins))
        (ts-fb-ticks 128 528 pins))
 :hints (("Goal" :use ((:instance ts-fin-join (a 101) (b 1) (k 554)) (:instance ts-fin-join (a 22) (b 103) (k 531)))
    :expand ((ts-fb-ticks 128 528 pins) (ts-fb-ticks 127 529 pins) (ts-fb-ticks 126 530 pins)
          (ts-fb-ticks 103 553 pins) (ts-fb-ticks 1 655 pins) (ts-fb-ticks 0 656 pins))
    :in-theory (union-theories '(ts-rad-window-pins (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fin-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(defthmd ts-fin-the-head-normalization-prefix-is-on-the-first-656-original-edges
 (let* ((clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins)))
  (implies (ts-nc-live-window-p 656 pins prior)
    (and (ts-pc-normalization-pins-p (ts-fb-ticks 8 0 pins) (ts-midhist-scan-rows 64 8 pins) (ts-fb-ticks 8 520 pins) (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins) (ts-fb-ticks 101 554 pins) (nth 655 pins) prior)
         (equal (ts-join-after-root clear chunks scale (ts-rad-window-pins (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins) (ts-fb-ticks 101 554 pins) (nth 655 pins)) prior) (ts-mp-state-at 656 pins prior)))))
 :hints (("Goal" :use ((:instance ts-midhist-the-square-scan-records-are-the-original-ordered-eight-clock-rows (k 8) (n 64))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 8)) (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 520)) (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 528))
     (:instance ts-range-prefix-live (k 0) (n 8) (i 8)) (:instance ts-range-prefix-live (k 520) (n 8) (i 8))
     (:instance ts-range-tick-state (k 0) (n 8) (i 8)) (:instance ts-range-tick-state (k 520) (n 8) (i 8))
     (:instance ts-last-live-interval (k 528) (n 128)) (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 528) (n 128)))
   :in-theory (union-theories '(ts-pc-normalization-pins-p ts-clear-root-entry ts-clear-scan-end ts-join-after-root ts-fin-root-layout ts-fin-zero ts-range-length
      (:e natp) (:e <) (:e binary-+) (:e binary-*) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fin-run-append
 (equal (ts-run-contacts-p (append a b) prior) (and (ts-run-contacts-p a prior) (ts-run-contacts-p b (ts-row-replay a prior))))
 :hints (("Goal" :induct (ts-row-replay a prior) :in-theory (union-theories '((:induction ts-row-replay) ts-run-contacts-p ts-row-replay binary-append
    endp car-cons cdr-cons (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-fin-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))


(local (defthmd ts-fin-divider-layout
 (equal (ts-qn-window-pins (nth 18 pins) (ts-fb-ticks 63 19 pins) (nth 82 pins) (ts-fb-ticks 60 83 pins) (nth 143 pins))
        (ts-fb-ticks 126 18 pins))
 :hints (("Goal" :use ((:instance ts-fin-join (a 60) (b 1) (k 83)) (:instance ts-fin-join (a 63) (b 62) (k 19)))
   :expand ((ts-fb-ticks 126 18 pins) (ts-fb-ticks 62 82 pins) (ts-fb-ticks 1 143 pins) (ts-fb-ticks 0 144 pins))
   :in-theory (union-theories '(ts-qn-window-pins (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defun ts-fin-gain-record (pins)
 (list (list (ts-fb-ticks 18 0 pins) (nth 18 pins) (ts-fb-ticks 63 19 pins) (nth 82 pins)
             (ts-fb-ticks 60 83 pins) (nth 143 pins)) (ts-fb-ticks 8 144 pins)))
(local (defthmd ts-fin-nth-cons (equal (nth j (cons a b)) (if (zp j) a (nth (1- j) b)))
 :hints (("Goal" :expand ((nth j (cons a b)))))))
(local (defthmd ts-fin-gain-prep
 (let* ((r (ts-fin-gain-record pins)) (parts (car r)))
    (and (equal (ts-nw-prep parts) (ts-fb-ticks 144 0 pins)) (equal (cadr r) (ts-fb-ticks 8 144 pins))
         (ts-nw-layout-p parts) (equal (len (cadr r)) 8)))
 :hints (("Goal" :use ((:instance ts-fin-join (k 0) (a 18) (b 126)))
  :in-theory (union-theories '(ts-nw-prep ts-nw-window ts-nw-layout-p ts-fin-gain-record ts-fin-nth-cons ts-fin-divider-layout ts-range-length
    car-cons cdr-cons (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fin-gain-row
 (let* ((all (ts-fb-ticks 152 0 pins)) (r (ts-fin-gain-record pins)))
   (and (implies (ts-run-contacts-p all prior) (ts-ret-record-p r prior))
        (equal (ts-nw-next r prior) (ts-row-replay all prior))
        (equal (ts-ret-first-pin r) (nth 0 pins))))
 :hints (("Goal" :use (ts-fin-gain-prep (:instance ts-fin-join (k 0) (a 144) (b 8))
     (:instance ts-fin-run-append (a (ts-fb-ticks 144 0 pins)) (b (ts-fb-ticks 8 144 pins)))
     (:instance ts-head-logit-replay-of-appended-history (left (ts-fb-ticks 144 0 pins)) (right (ts-fb-ticks 8 144 pins))))
   :expand ((ts-fb-ticks 144 0 pins))
   :in-theory (union-theories '(ts-ret-record-p ts-nw-next ts-frame-next-row ts-ret-first-pin car-cons
     (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-fin-gain-rows (n k pins)
 (if (zp n) nil (cons (ts-fin-gain-record (nthcdr k pins)) (ts-fin-gain-rows (1- n) (+ k 152) pins))))
(local (defthmd ts-fin-gain-order
 (implies (and (posp n) (natp k))
  (and (natp (1- n)) (natp k) (natp (+ k 152)) (natp (* 152 (1- n))) (equal (+ 152 (* 152 (1- n))) (* 152 n))
       (equal (+ (+ k 152) (* 152 (1- n))) (+ k (* 152 n)))))))
(defthmd ts-fin-all-final-gain-records-execute-on-the-original-152-clock-rows
 (let* ((start (ts-mp-state-at k pins prior)) (nclocks (* 152 n)) (rows (ts-fin-gain-rows n k pins)))
  (implies (and (natp k) (natp n) (ts-run-contacts-p (ts-fb-ticks nclocks k pins) start))
    (and (ts-ret-trace-p n rows start) (equal (ts-ret-after n rows start) (ts-mp-state-at (+ k nclocks) pins prior)))))
 :hints (("Goal" :induct (ts-fin-gain-rows n k pins) :in-theory (union-theories '((:induction ts-fin-gain-rows) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-fin-gain-order
       (:instance ts-fin-join (a 152) (b (* 152 (1- n))))
       (:instance ts-fin-run-append (a (ts-fb-ticks 152 k pins)) (b (ts-fb-ticks (* 152 (1- n)) (+ k 152) pins)) (prior (ts-mp-state-at k pins prior)))
       (:instance ts-fin-gain-row (pins (nthcdr k pins)) (prior (ts-mp-state-at k pins prior)))
       (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 152)))
    :expand ((ts-fin-gain-rows n k pins))
    :in-theory (union-theories '(ts-ret-trace-p ts-ret-after ts-fin-shift-ticks car-cons cdr-cons endp natp posp zp acl2::unicity-of-0
        commutativity-of-+ fix (:e natp) (:e zp) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-fin-gain-rows ts-ret-trace-p ts-ret-after natp zp acl2::unicity-of-0 commutativity-of-+ fix
      (:e zp) (:e endp) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))


(local (defthmd ts-fin-first-gain-pin
 (equal (ts-ret-next-pin (ts-fin-gain-rows 64 656 pins) q) (nth 656 pins))
 :hints (("Goal" :expand ((ts-fin-gain-rows 64 656 pins))
    :in-theory (union-theories '(ts-ret-next-pin ts-fin-gain-row acl2::nth-of-nthcdr car-cons (:e nfix) (:e zp) (:e binary-+) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fin-gain-ready-p (pins prior)
 (and (ts-iter-agrees-p nil (ts-mp-env-at 656 pins prior))
      (ts-run-contacts-p (ts-fb-ticks 9728 656 pins) (ts-mp-state-at 656 pins prior))))
(defthmd ts-fin-the-final-normalization-and-vocabulary-through-commit-share-one-clock-history
 (let* ((last-root (ts-join-after-root (ts-fb-ticks 8 0 pins) (ts-midhist-scan-rows 64 8 pins) (ts-fb-ticks 8 520 pins) (ts-rad-window-pins (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins) (ts-fb-ticks 101 554 pins) (nth 655 pins)) prior))
        (gains (ts-fin-gain-rows 64 656 pins)) (frame (ts-ret-after 64 gains last-root)) (tail (nthcdr 10384 pins))
        (clears (ts-fb-ticks 4096 0 tail)) (head (ts-fb-ticks 262144 4096 tail)) (mass (ts-fb-ticks 2048 266240 tail))
        (draw (nth 268288 tail)) (rotate (nth 268289 tail)) (product (ts-fb-ticks 64 268290 tail)) (cdf (ts-fb-ticks 1024 268354 tail)))
  (implies (and (ts-fin-gain-ready-p pins prior) (ts-nc-live-window-p 279762 pins prior)
       (ts-last-ready-p tail (ts-mp-state-at 10384 pins prior)))
    (and (equal frame (ts-mp-state-at 10384 pins prior))
         (ts-pc-head-clock-trace-p (ts-fb-ticks 8 0 pins) (ts-midhist-scan-rows 64 8 pins) (ts-fb-ticks 8 520 pins) (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins) (ts-fb-ticks 101 554 pins) (nth 655 pins) prior gains clears head)
         (ts-join-sampling-clocks-p clears head frame mass (car draw) (cadr draw) (car rotate) (cadr rotate) product cdf)
         (equal (ts-cdf-generator-words clears head frame mass (car draw) (cadr draw)) (ts-last-observed-words tail frame))
         (equal (ts-head-arithmetic-slot-env 1023 cdf (ts-cdf-selection-entry clears head frame mass (car draw) (cadr draw) (car rotate) (cadr rotate) product)) (ts-mp-env-at 279761 pins prior)))))
 :hints (("Goal" :use (ts-fin-the-head-normalization-prefix-is-on-the-first-656-original-edges
    (:instance ts-fin-all-final-gain-records-execute-on-the-original-152-clock-rows (n 64) (k 656))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 279762) (i 656))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 10384) (n 269378))
    (:instance ts-last-the-original-269378-clock-history-supplies-the-entire-vocabulary-and-sampling-schedule
        (pins (nthcdr 10384 pins)) (prior (ts-mp-state-at 10384 pins prior))))
  :in-theory (union-theories '(ts-pc-head-clock-trace-p ts-fin-gain-ready-p ts-fin-first-gain-pin ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
    ts-mp-env-at (:e natp) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-fin-register-words
 (equal (ts-last-observed-words pins prior) (ts-rng-current-words (ts-mp-env-at 268288 pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-last-observed-words ts-rng-current-words) (theory 'minimal-theory))))))
(defthmd ts-fin-all-690146-clocks-from-the-fifth-attention-output-to-the-trained-temperature-one-tape-write
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (ts-fj-layer-state 24 4 pos ram tape)) (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom))))
        (words (ts-rng-current-words (ts-mp-env-at 689056 raw start))) (cross (ts-mp-env-at 690145 raw start)))
  (implies (and (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (ts-fin-gain-ready-p (nthcdr 410384 raw) (ts-mp-state-at 410384 raw start))
     (ts-last-ready-p (nthcdr 420768 raw) (ts-mp-state-at 420768 raw start)))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-outtail-from-the-fifth-attention-output-projection-through-the-last-residual-to-the-trained-temperature-one-commit
      (clear (ts-fb-ticks 8 0 (nthcdr 410384 raw)))
      (chunks (ts-midhist-scan-rows 64 8 (nthcdr 410384 raw)))
      (scale (ts-fb-ticks 8 520 (nthcdr 410384 raw)))
      (read (nth 528 (nthcdr 410384 raw)))
      (hold (nth 529 (nthcdr 410384 raw)))
      (issue (nth 530 (nthcdr 410384 raw)))
      (digits (ts-fb-ticks 22 531 (nthcdr 410384 raw)))
      (terminal (nth 553 (nthcdr 410384 raw)))
      (held (ts-fb-ticks 101 554 (nthcdr 410384 raw)))
      (store (nth 655 (nthcdr 410384 raw)))
      (gains (ts-fin-gain-rows 64 656 (nthcdr 410384 raw)))
      (clears (ts-fb-ticks 4096 0 (nthcdr 420768 raw))) (head-pins (ts-fb-ticks 262144 4096 (nthcdr 420768 raw))) (mass-pins (ts-fb-ticks 2048 266240 (nthcdr 420768 raw)))
      (rst (car (nth 268288 (nthcdr 420768 raw)))) (rx (cadr (nth 268288 (nthcdr 420768 raw)))) (rotate-rst (car (nth 268289 (nthcdr 420768 raw)))) (rotate-rx (cadr (nth 268289 (nthcdr 420768 raw))))
      (product-pins (ts-fb-ticks 64 268290 (nthcdr 420768 raw))) (cdf-pins (ts-fb-ticks 1024 268354 (nthcdr 420768 raw))))
    (:instance ts-fin-the-final-normalization-and-vocabulary-through-commit-share-one-clock-history
       (pins (nthcdr 410384 raw)) (prior (ts-mp-state-at 410384 raw start)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins raw) (prior start) (n 690146) (i 410384))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (pins raw) (prior start) (k 410384) (n 279762)))
 :in-theory (union-theories '(ts-fin-register-words acl2::nthcdr-of-nthcdr ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
    ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e nfix) (:e natp) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-fin-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))
(local (defthmd ts-fin-prefix-to-draw
 (let ((head-prefix (append prefix (ts-fb-ticks 420768 0 raw))))
  (and (equal (append head-prefix (ts-fb-ticks 268288 0 (nthcdr 420768 raw))) (append prefix (ts-fb-ticks 689056 0 raw)))
       (equal (ts-row-replay head-prefix prior) (ts-mp-state-at 420768 raw (ts-row-replay prefix prior)))))
 :hints (("Goal" :use ((:instance ts-fin-join (k 0) (a 420768) (b 268288) (pins raw))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0) (n 420768) (pins raw) (prior (ts-row-replay prefix prior))))
   :in-theory (union-theories '(ts-fin-append-associative ts-fin-shift-ticks ts-head-logit-replay-of-appended-history ts-fin-zero
       (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fin-history-words-and-phase
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (head (nthcdr 420768 raw))
        (frame (ts-mp-state-at 420768 raw start)) (history (append prefix (ts-fb-ticks 689056 0 raw))))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
        (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
    (and (ts-last-ready-p head frame)
         (equal (ts-rng-current-words (ts-mp-env-at 689056 raw start)) (ts-history-words-from-reset history reset)))))
 :hints (("Goal" :use ((:instance ts-fin-prefix-to-draw (prior (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-last-the-reset-and-serial-prefix-supply-the-two-draw-words-on-the-original-clock-history
       (prefix (append prefix (ts-fb-ticks 420768 0 raw))) (pins (nthcdr 420768 raw))))
   :in-theory (union-theories '(ts-fin-register-words ts-last-ready-p ts-rng-words-p ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
      (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fin-the-690146-clock-tail-commits-the-trained-token-for-the-words-established-by-the-serial-reset-prefix
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (ts-fin-gain-ready-p (nthcdr 410384 raw) (ts-mp-state-at 410384 raw start))
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-fin-history-words-and-phase
    (:instance ts-fin-all-690146-clocks-from-the-fifth-attention-output-to-the-trained-temperature-one-tape-write
       (start (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
