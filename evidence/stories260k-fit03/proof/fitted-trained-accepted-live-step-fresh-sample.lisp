; Compute every accepted live request from its launch to the fresh-model sampled result.
(in-package "SV")
(include-book "fitted-trained-step-tape-retention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cache-prefix" :dir :fit14-accepted :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd ts-lpos-layer-clock-is-natural-and-covers-its-prefix
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lfront-layer-clock pos)) (natp (ts-lfront-output-clock pos))
       (<= 94352 (ts-lfront-layer-clock pos)) (<= 108944 (ts-lfront-layer-clock pos))
       (<= 109456 (ts-lfront-layer-clock pos)) (<= (ts-lfront-output-clock pos) (ts-lfront-layer-clock pos))))
 :hints (("Goal" :in-theory (enable ts-lfront-layer-clock ts-lfront-output-clock ts-latt-clock-span
        ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
        natp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-lpos-clock-arithmetic
 (implies (unsigned-byte-p 7 pos)
  (let* ((clock (ts-lfront-layer-clock pos)) (normalizer (ts-lpos-fifth-normalizer-clock pos))
         (end (ts-lpos-end-clock pos)) (proj (ts-lpos-fifth-projection-clock pos)))
   (and (natp normalizer) (natp end) (natp proj) (natp (* 4 clock))
        (<= normalizer end) (<= proj end) (<= (ts-lfront-output-clock pos) clock))))
 :hints (("Goal" :use (ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
   :in-theory (e/d (ts-lpos-fifth-normalizer-clock ts-lpos-end-clock ts-lpos-fifth-projection-clock natp)
                   (ts-lfront-layer-clock ts-lfront-output-clock))))))

(local (defthmd ts-lpos-position-index-in-range
 (implies (and (natp pos) (posp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
  (and (unsigned-byte-p 7 pos) (natp (1+ pos)) (unsigned-byte-p 7 (1+ pos)) (< pos limit)
       (natp (1- n)) (equal (+ (1+ pos) (1- n)) (+ pos n))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-lpos-prefix-clock-is-natural
 (implies (and (natp pos) (natp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
  (natp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
     :in-theory (union-theories '((:induction ts-lpos-prefix-clock) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lpos-position-index-in-range ts-lpos-clock-arithmetic)
    :expand ((ts-lpos-prefix-clock pos n))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-lpos-prefix-clock pos 0))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-fb-length (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

(local (defun ts-lpos-start-and-take (n s pins prior)
 (if (or (zp n) (endp pins)) (list s pins prior)
  (ts-lpos-start-and-take (1- n) (ts-body-next-coordinate s) (cdr pins) (ts-row-state-after prior (car pins))))))

(local (defthmd ts-lpos-qualified-history-has-qualified-prefixes
 (implies (and (natp n) (<= n (len pins))
               (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
  (and (ts-run-before-head-p s (take n pins)) (ts-run-contacts-p (take n pins) prior)))
 :hints (("Goal" :induct (ts-lpos-start-and-take n s pins prior)
    :in-theory (union-theories '((:induction ts-lpos-start-and-take) ts-run-before-head-p ts-run-contacts-p
      take len natp zp endp car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory))))))

(local (defun ts-lpos-tick-prefix-induct (n m k)
 (if (zp n) (list m k) (ts-lpos-tick-prefix-induct (1- n) (1- m) (1+ k)))))

(local (defthmd ts-lpos-ticks-restrict-to-a-prefix
 (implies (and (natp n) (natp m) (natp k) (<= n m))
  (equal (take n (ts-fb-ticks m k pins)) (ts-fb-ticks n k pins)))
 :hints (("Goal" :induct (ts-lpos-tick-prefix-induct n m k)
   :in-theory (e/d (ts-fb-ticks take natp zp) (nth))))))

(local (defthmd ts-lpos-index-difference
 (implies (and (integerp start) (integerp limit))
  (equal (+ start (- limit start)) limit))
 :hints (("Goal" :in-theory (enable acl2::commutativity-2-of-+)))))

(local (defthmd ts-lpos-executable-position-ends-with-the-fifth-layer
 (equal (ts-lpos-model-output pos ram tape)
    (acl2::tp-run-plan (acl2::tp-layer 4 pos) (ts-lpos-fifth-layer-entry pos ram tape)
                       (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :use ((:instance acl2::s14-position-executes-embedding-then-five-real-layers
         (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::ram ram) (acl2::tape tape) (acl2::pos pos)))
    :expand ((:free (ell st) (acl2::s14-run-layer-prefix 5 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 4 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 3 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 2 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 1 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 0 ell pos st (acl2::stories260k-fixed-rom) tape)))
    :in-theory (union-theories '(ts-lpos-model-output ts-lpos-fifth-layer-entry ts-qjoin-embedded
       (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailframe-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-tailframe-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-tailframe-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))

(local (defthmd ts-lpos-sampler-clock-arithmetic-strict
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lpos-commit-clock pos)) (natp (ts-lpos-draw-clock pos)) (natp (ts-lpos-phase-clock pos))
       (< (ts-lpos-end-clock pos) (ts-lpos-commit-clock pos))
       (equal (+ (ts-lpos-fifth-projection-clock pos) 690145) (1- (ts-lpos-commit-clock pos)))))
 :hints (("Goal" :use (ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
    :in-theory (e/d (ts-lpos-commit-clock ts-lpos-draw-clock ts-lpos-phase-clock ts-lpos-end-clock
        ts-lpos-fifth-projection-clock ts-lfront-layer-clock natp) (ts-lpos-fifth-normalizer-clock ts-lfront-output-clock))))))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))



(defthmd ts-lpos-split-positions-run-the-same-executable-plan
 (equal (ts-lpos-model-prefix n pos ram tape)
        (acl2::tp-run-plan (acl2::m5d-positions pos n) ram (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :induct (ts-lpos-model-prefix n pos ram tape)
  :in-theory (union-theories '((:induction ts-lpos-model-prefix) zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance acl2::s14-splitting-a-reference-plan-preserves-execution
           (acl2::p (acl2::tp-position pos)) (acl2::q (acl2::m5d-positions (1+ pos) (1- n)))
           (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :expand ((ts-lpos-model-prefix n pos ram tape) (acl2::m5d-positions pos n))
    :in-theory (union-theories '(ts-lpos-model-output zp natp posp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-lpos-model-prefix n pos ram tape) (acl2::m5d-positions pos n))
    :in-theory (union-theories '(acl2::tp-run-plan zp (:e endp)) (theory 'minimal-theory)))))

(defthmd ts-lpos-extending-the-tape-preserves-every-executable-prefix-computed-before-the-extension
 (implies (and (natp n) (natp pos) (<= (+ n pos) (len tape)))
    (equal (ts-lpos-model-prefix n pos ram (append tape suffix))
           (ts-lpos-model-prefix n pos ram tape)))
 :hints (("Goal" :use (
    (:instance acl2::m5d-compute-on-prefix (acl2::plan (acl2::m5d-positions pos n))
        (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape) (acl2::suffix suffix))
    (:instance acl2::m5d-positions-tape-footprint (acl2::pos pos) (acl2::count n) (acl2::n (len tape))))
  :in-theory (union-theories '(ts-lpos-split-positions-run-the-same-executable-plan acl2::commutativity-of-+
       natp (:type-prescription len)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-lpos-model-prefix-cut-induction (a pos ram tape)
 (if (zp a) (list pos ram) (ts-lpos-model-prefix-cut-induction (1- a) (1+ pos) (ts-lpos-model-output pos ram tape) tape))))

(defthmd ts-lpos-executable-prefixes-compose
 (implies (and (natp a) (natp b) (natp pos))
  (equal (ts-lpos-model-prefix b (+ pos a) (ts-lpos-model-prefix a pos ram tape) tape)
         (ts-lpos-model-prefix (+ a b) pos ram tape)))
 :hints (("Goal" :induct (ts-lpos-model-prefix-cut-induction a pos ram tape)
   :in-theory (union-theories '((:induction ts-lpos-model-prefix-cut-induction) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :expand ((ts-lpos-model-prefix a pos ram tape) (ts-lpos-model-prefix (+ a b) pos ram tape))
   :in-theory (union-theories '(natp posp zp acl2::fold-consts-in-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+
         acl2::unicity-of-0 fix-of-number (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-lpos-model-prefix 0 pos ram tape))
   :in-theory (union-theories '(natp zp acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
       (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-greedy-suffix-never-stores-logits
 (acl2::s14-plan-does-not-write-bank (nthcdr 6 (acl2::tp-head pos)) :logit)
 :hints (("Goal" :in-theory (enable acl2::tp-head acl2::tp-rms acl2::tp-block
     acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank)))))

(local (defthmd ts-lpos-head-trailing-blocks-retain-each-score
 (equal (acl2::tp-read (list :logit i) (acl2::tp-run-plan (nthcdr 6 (acl2::tp-head pos)) ram rom tape) rom tape)
        (acl2::tp-read (list :logit i) ram rom tape))
 :hints (("Goal" :use (ts-lpos-greedy-suffix-never-stores-logits
     (:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
        (acl2::addr (list :logit i)) (acl2::plan (nthcdr 6 (acl2::tp-head pos)))
        (acl2::ram ram) (acl2::rom rom) (acl2::tape tape)))
  :in-theory (union-theories '(member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-head-trailing-blocks-retain-the-entire-score-list
 (equal (acl2::ts-read-logits count (acl2::tp-run-plan (nthcdr 6 (acl2::tp-head pos)) ram rom tape) rom tape)
        (acl2::ts-read-logits count ram rom tape))
 :hints (("Goal" :induct (acl2::ts-read-logits count ram rom tape)
          :in-theory (e/d (acl2::ts-read-logits ts-lpos-head-trailing-blocks-retain-each-score)
                      (acl2::tp-read acl2::tp-run-plan acl2::tp-head))))))

(local (defthmd ts-lpos-head-blocks-split-at-the-end-of-scoring
 (equal (append (take 6 (acl2::tp-head pos)) (nthcdr 6 (acl2::tp-head pos)))
        (acl2::tp-head pos))
 :hints (("Goal" :in-theory (enable acl2::tp-head acl2::tp-rms acl2::tp-block)))))

(local (defthmd ts-lpos-full-reference-plan-decomposes-into-positions-and-head
 (equal (acl2::tp-plan 0 (len tape))
        (append (acl2::m5d-positions 0 (len tape)) (acl2::tp-head (1- (len tape)))))
 :hints (("Goal" :use ((:instance acl2::m5d-plan-split (acl2::pos 0) (acl2::old (len tape)) (acl2::more 0)))
  :expand ((acl2::tp-plan (len tape) 0))
  :in-theory (union-theories '(natp (:type-prescription len) acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
      (:e zp) (:e natp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-reference-head-score-list-is-unchanged-by-the-trailing-blocks
 (equal (acl2::ts-read-logits count (acl2::tp-run-plan (acl2::tp-head pos) ram rom tape) rom tape)
        (acl2::ts-read-logits count (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape) rom tape))
 :hints (("Goal" :use (ts-lpos-head-blocks-split-at-the-end-of-scoring
    (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
       (acl2::p (take 6 (acl2::tp-head pos))) (acl2::q (nthcdr 6 (acl2::tp-head pos)))
       (acl2::ram ram) (acl2::rom rom) (acl2::tape tape))
    (:instance ts-lpos-head-trailing-blocks-retain-the-entire-score-list (ram (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape))))
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-the-terminal-executable-score-vector-matches-fresh-sampling
 (let* ((pos (1- (len tape)))
        (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
        (rom (acl2::stories260k-fixed-rom)))
   (equal (acl2::ts-sample (ts-head-maximum-reference-score-vector pos ram tape)
              (car (car (acl2::tp-get :exp rom))) words)
          (acl2::ts-fresh-sample rom tape words)))
 :hints (("Goal"
  :in-theory (union-theories '(ts-head-maximum-reference-score-vector ts-lpos-split-positions-run-the-same-executable-plan
    ts-lpos-full-reference-plan-decomposes-into-positions-and-head ts-lpos-reference-head-score-list-is-unchanged-by-the-trailing-blocks
    acl2::ts-fresh-sample acl2::s14-splitting-a-reference-plan-preserves-execution)
   (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(defun ts-lpos-request-limit (regs) (loghead 7 (1- (nth 5 regs))))
(defun ts-lpos-launched-state (rst rx prior) (ts-row-state-after prior (list rst rx)))

(local (defthmd ts-lpos-the-launched-cursor-reads-the-first-scheduled-pin
 (implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
   (equal (ts-body-state (ts-qn-env (nth 0 raw) (ts-lpos-launched-state rst rx prior)))
       (ts-ed-coordinate 0 cached (ts-lpos-request-limit regs))))
 :hints (("Goal" :use ((:instance ts-run-decoded-step-establishes-the-model-coordinate (pins (list (nth 0 raw)))))
  :in-theory (union-theories '(ts-lpos-request-limit ts-lpos-launched-state ts-body-current ts-qn-env ts-run-initial
     ts-ed-coordinate nth car-cons cdr-cons (:e <) (:e zp) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-both-arithmetic-engines-align-on-the-first-tape-clock
 (let ((entry (ts-lpos-launched-state rst rx prior)) (first (list (nth 0 raw))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
                (ts-iter-initial-engines-p first entry))
     (and (ts-iter-agrees-p nil (ts-qn-env (nth 0 raw) entry))
          (ts-iter-agrees-p t (ts-qn-env (nth 0 raw) entry)))))
 :hints (("Goal" :use ((:instance ts-iter-both-idle-engines-match-the-entry-from-the-decoded-step (pins (list (nth 0 raw)))))
  :in-theory (union-theories '(ts-lpos-launched-state ts-iter-engines-match-p ts-qn-env car-cons cdr-cons
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-an-accepted-step-with-ready-arithmetic-enters-at-the-cached-tape-position
 (let* ((entry (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs)))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (unsigned-byte-p 7 cached) (<= cached limit)
       (ts-iter-initial-engines-p (list (nth 0 pins)) entry) (ts-fp-safe-p entry) (ts-dual-lut-ready-p entry)
       (ts-nc-live-window-p 520 pins entry) (ts-lpos-tape-snapshot-p cached limit entry tape)
       (ts-kframe-cache-prefix-agrees-p cached 0 entry ram tape))
    (ts-lpos-tape-p cached limit pins entry ram tape)))
 :hints (("Goal" :use (
    (:instance ts-lpos-the-launched-cursor-reads-the-first-scheduled-pin (raw pins))
    (:instance ts-lpos-both-arithmetic-engines-align-on-the-first-tape-clock (raw pins))
    (:instance ts-lpos-tape-snapshot-p-necc (start cached) (limit (ts-lpos-request-limit regs))
         (prior (ts-lpos-launched-state rst rx prior)) (pos cached))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers
         (p (nth 0 pins)) (prior (ts-lpos-launched-state rst rx prior))))
   :in-theory (union-theories '(ts-lpos-request-limit ts-lpos-tape-p ts-ed-entry-p ts-tailroot-state-p
       bitops::unsigned-byte-p-of-loghead (:e nfix) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(defun ts-lpos-request-terminal-clock (cached limit)
 (ts-lpos-prefix-clock cached (- limit cached)))
(defun ts-lpos-request-projection-clock (cached limit)
 (+ (ts-lpos-request-terminal-clock cached limit) (ts-lpos-fifth-projection-clock limit)))
(defun ts-lpos-request-before-scoring-clock (cached limit)
 (+ (ts-lpos-request-projection-clock cached limit) 424864))
(defun ts-lpos-request-commit-clock (cached limit)
 (+ (ts-lpos-request-projection-clock cached limit) 690146))

(local (defthmd ts-lpos-request-clock-arithmetic
 (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
  (let* ((k (ts-lpos-request-terminal-clock cached limit)) (proj (ts-lpos-request-projection-clock cached limit))
         (score (ts-lpos-request-before-scoring-clock cached limit)) (commit (ts-lpos-request-commit-clock cached limit)))
   (and (natp k) (natp proj) (natp score) (natp commit) (natp (+ k 520)) (natp (+ k (ts-lpos-end-clock limit)))
     (<= k proj) (<= k score) (<= (+ k 520) commit) (<= (+ k (ts-lpos-end-clock limit)) commit))))
 :hints (("Goal" :use (
    (:instance ts-lpos-prefix-clock-is-natural (pos cached) (n (- limit cached)))
    (:instance ts-lpos-clock-arithmetic (pos limit))
    (:instance ts-lpos-layer-clock-is-natural-and-covers-its-prefix (pos limit))
    (:instance ts-lpos-sampler-clock-arithmetic-strict (pos limit)))
  :in-theory (e/d (ts-lpos-request-terminal-clock ts-lpos-request-projection-clock ts-lpos-request-before-scoring-clock
       ts-lpos-request-commit-clock ts-lpos-end-clock ts-lpos-fifth-projection-clock ts-lpos-commit-clock natp
       unsigned-byte-p integer-range-p)
    (ts-lpos-fifth-normalizer-clock ts-lpos-prefix-clock ts-lfront-layer-clock ts-lfront-output-clock))
  :do-not-induct t))))

(local (defthmd ts-lpos-an-accepted-request-has-all-earlier-core-clock-contacts
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (coord (ts-run-initial cached limit)) (all (ts-fb-ticks n 0 pins)))
 (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
       (natp k) (natp n) (<= k n)
       (ts-run-before-head-p coord all) (ts-run-contacts-p all start))
   (and (ts-run-before-head-p coord (ts-fb-ticks k 0 pins))
        (ts-run-contacts-p (ts-fb-ticks k 0 pins) start))))
 :hints (("Goal" :use (
     (:instance ts-fb-length (k 0))
     (:instance ts-lpos-qualified-history-has-qualified-prefixes (n k) (s (ts-run-initial cached (ts-lpos-request-limit regs)))
        (pins (ts-fb-ticks n 0 pins)) (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-lpos-ticks-restrict-to-a-prefix (n k) (m n) (k 0)))
  :in-theory (union-theories '((:e natp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))


(defun ts-lpos-request-entry-p (rst rx prior receiver regs transmitter cached pins tape)
 (let ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior)))
  (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
       (unsigned-byte-p 7 cached) (<= cached limit)
       (equal (nth 5 regs) (len tape)) (posp (len tape)) (<= (len tape) 128)
       (ts-iter-initial-engines-p (list (nth 0 pins)) start) (ts-fp-safe-p start) (ts-dual-lut-ready-p start)
       (ts-lpos-tape-snapshot-p cached limit start tape)
       (ts-kframe-cache-prefix-agrees-p cached 0 start (ts-lpos-model-prefix cached 0 nil tape) tape))))

(defun ts-lpos-request-precursor-p (rst rx prior regs cached pins)
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (clock (ts-lpos-request-before-scoring-clock cached limit))
        (program (ts-run-initial cached limit)) (history (ts-fb-ticks clock 0 pins)))
  (and (ts-run-before-head-p program history) (ts-run-contacts-p history start))))

(local (defthmd ts-lpos-the-accepted-request-length-and-clock-cuts
 (let* ((limit (ts-lpos-request-limit regs)) (k (ts-lpos-request-terminal-clock cached limit))
        (proj (ts-lpos-request-projection-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (commit (ts-lpos-request-commit-clock cached limit)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
   (and (equal limit (1- (len tape))) (unsigned-byte-p 7 limit)
       (natp k) (natp proj) (natp score) (natp commit) (natp (+ k 520)) (natp (+ k (ts-lpos-end-clock limit)))
       (<= k proj) (<= k score) (<= (+ k 520) commit) (<= (+ k (ts-lpos-end-clock limit)) commit))))
 :hints (("Goal" :use ((:instance ts-lpos-request-clock-arithmetic (limit (ts-lpos-request-limit regs))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit acl2::loghead-identity
      unsigned-byte-p integer-range-p posp natp (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-the-qualified-request-supplies-its-initial-tape-entry
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (ts-lpos-tape-p cached limit pins start (ts-lpos-model-prefix cached 0 nil tape) tape)))
 :hints (("Goal" :use (
    ts-lpos-the-accepted-request-length-and-clock-cuts
    (:instance ts-lpos-an-accepted-step-with-ready-arithmetic-enters-at-the-cached-tape-position
       (ram (ts-lpos-model-prefix cached 0 nil tape)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (prior (ts-lpos-launched-state rst rx prior))
       (n (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) (i 520)))
  :in-theory (union-theories '(ts-lpos-request-entry-p natp (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-the-terminal-prefix-has-its-certified-cursor-and-contacts
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (k (ts-lpos-request-terminal-clock cached limit)) (hist (ts-fb-ticks k 0 pins))
        (coord (ts-run-initial cached limit)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
         (ts-lpos-request-precursor-p rst rx prior regs cached pins))
    (and (equal coord (ts-body-current hist start)) (ts-body-canonical-active-p coord)
       (ts-run-before-head-p coord hist) (ts-run-contacts-p hist start)
       (ts-lpos-tape-snapshot-p cached limit start tape)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (nth 0 pins) start)) 0))))
 :hints (("Goal" :use (
    ts-lpos-the-accepted-request-length-and-clock-cuts
    (:instance ts-lpos-an-accepted-request-has-all-earlier-core-clock-contacts
       (k (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)))
       (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
    (:instance ts-run-decoded-step-establishes-the-model-coordinate
       (pins (ts-fb-ticks (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
    (:instance ts-tailphase-an-accepted-serial-step-begins-with-the-physical-sampler-idle (q (nth 0 pins))))
  :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-precursor-p ts-lpos-launched-state acl2::loghead-identity (:e natp))
        (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-terminal-prefix-model-agrees-with-computing-from-zero
 (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
  (equal (ts-lpos-model-prefix (- limit cached) cached (ts-lpos-model-prefix cached 0 nil tape) tape)
         (ts-lpos-model-prefix limit 0 nil tape)))
 :hints (("Goal" :use ((:instance ts-lpos-executable-prefixes-compose (a cached) (b (- limit cached)) (pos 0) (ram nil)))
  :in-theory (union-theories '(ts-lpos-index-difference unsigned-byte-p integer-range-p natp
       acl2::unicity-of-0 fix-of-number (:e expt) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-an-accepted-step-reaches-the-terminal-position-with-the-executable-cache
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (k (ts-lpos-request-terminal-clock cached limit)) (commit (ts-lpos-request-commit-clock cached limit)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins)
        (ts-nc-live-window-p commit pins start))
   (ts-lpos-tape-p limit limit (nthcdr k pins) (ts-mp-state-at k pins start)
       (ts-lpos-model-prefix limit 0 nil tape) tape)))

 :hints (("Goal" :use (
    ts-lpos-the-accepted-request-length-and-clock-cuts
    ts-lpos-the-qualified-request-supplies-its-initial-tape-entry
    ts-lpos-the-terminal-prefix-has-its-certified-cursor-and-contacts
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (prior (ts-lpos-launched-state rst rx prior))
       (n (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
       (i (+ (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)) 520)))
    (:instance ts-lpos-the-tape-snapshot-and-live-pre-scoring-prefix-supply-the-terminal-position
       (start cached) (limit (ts-lpos-request-limit regs)) (prior (ts-lpos-launched-state rst rx prior))
       (ram (ts-lpos-model-prefix cached 0 nil tape)) (coord (ts-run-initial cached (ts-lpos-request-limit regs))))
    (:instance ts-lpos-terminal-prefix-model-agrees-with-computing-from-zero (limit (ts-lpos-request-limit regs))))
  :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-terminal-clock) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(defun ts-lpos-request-projection-ram (limit tape)
 (ts-lpos-fifth-layer-entry limit (ts-lpos-model-prefix limit 0 nil tape) tape))

(defthmd ts-lpos-an-accepted-step-delivers-the-fifth-layer-projection-vectors-at-the-request-clock
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (k (ts-lpos-request-projection-clock cached limit)) (st (ts-mp-state-at k pins start))
        (ref (ts-fj-layer-state 24 4 limit (ts-lpos-request-projection-ram limit tape) tape)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins)
        (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
    (and (ts-ref-x-ram-agrees-p st ref tape) (ts-src-input-vector-agrees-p 55 st ref tape)
         (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 limit limit) (nth k pins) st))))
 :hints (("Goal" :use (
    ts-lpos-the-accepted-request-length-and-clock-cuts
    (:instance ts-lpos-clock-arithmetic (pos (ts-lpos-request-limit regs)))
    ts-lpos-an-accepted-step-reaches-the-terminal-position-with-the-executable-cache
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (prior (ts-lpos-launched-state rst rx prior))
       (n (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
       (i (+ (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)) (ts-lpos-end-clock (ts-lpos-request-limit regs)))))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)))
       (n (ts-lpos-end-clock (ts-lpos-request-limit regs))) (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-lpos-the-fifth-projection-receives-the-executable-vectors-at-every-position
       (pos (ts-lpos-request-limit regs)) (limit (ts-lpos-request-limit regs))
       (pins (nthcdr (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)) pins))
       (prior (ts-mp-state-at (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs))
                     pins (ts-lpos-launched-state rst rx prior)))
       (ram (ts-lpos-model-prefix (ts-lpos-request-limit regs) 0 nil tape))))
  :in-theory (union-theories '(ts-lpos-request-projection-ram ts-lpos-request-projection-clock
    ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr acl2::nfix-when-natp
    acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number (:compound-recognizer acl2::natp-compound-recognizer)
    (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-executing-the-terminal-position-from-its-prefix-is-the-full-executable-transformer
 (implies (posp (len tape))
  (equal (acl2::tp-run-plan (acl2::tp-layer 4 (1- (len tape)))
      (ts-lpos-request-projection-ram (1- (len tape)) tape) (acl2::stories260k-fixed-rom) tape)
    (ts-lpos-model-prefix (len tape) 0 nil tape)))
 :hints (("Goal" :use (
    (:instance ts-lpos-executable-position-ends-with-the-fifth-layer
       (pos (1- (len tape))) (ram (ts-lpos-model-prefix (1- (len tape)) 0 nil tape)))
    (:instance ts-lpos-executable-prefixes-compose (a (1- (len tape))) (b 1) (pos 0) (ram nil)))
  :expand ((:free (pos ram) (ts-lpos-model-prefix 1 pos ram tape))
            (:free (pos ram) (ts-lpos-model-prefix 0 pos ram tape)))
  :in-theory (union-theories '(ts-lpos-request-projection-ram natp posp (:type-prescription len)
      acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number acl2::fold-consts-in-+
      (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))


(defun ts-lpos-request-draw-clock (cached limit)
 (+ (ts-lpos-request-projection-clock cached limit) 689056))
(defun ts-lpos-request-serial-history (serial-prefix rst rx cached limit pins)
 (append serial-prefix (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-draw-clock cached limit) 0 pins))))

(local (defthmd ts-lpos-request-prefix-cuts-its-fitted-history
 (let ((k (ts-lpos-request-projection-clock cached limit)))
 (implies (natp k)
   (and (equal (append (ts-fb-ticks k 0 pins) (ts-fb-ticks 424864 0 (nthcdr k pins)))
               (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins))
        (equal (append (ts-fb-ticks k 0 pins) (ts-fb-ticks 689056 0 (nthcdr k pins)))
               (ts-fb-ticks (ts-lpos-request-draw-clock cached limit) 0 pins)))))
 :hints (("Goal" :use (
   (:instance ts-tailframe-shift-ticks (n 424864) (j 0) (k (ts-lpos-request-projection-clock cached limit)))
   (:instance ts-tailframe-shift-ticks (n 689056) (j 0) (k (ts-lpos-request-projection-clock cached limit)))
   (:instance ts-tailframe-join (a (ts-lpos-request-projection-clock cached limit)) (b 424864) (k 0))
   (:instance ts-tailframe-join (a (ts-lpos-request-projection-clock cached limit)) (b 689056) (k 0)))
  :in-theory (union-theories '(ts-lpos-request-before-scoring-clock ts-lpos-request-draw-clock
     acl2::unicity-of-0 acl2::commutativity-of-+ fix-of-number (:e natp) (:e equal))
   (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-request-prefix-reaches-the-fitted-projection-state
 (let ((k (ts-lpos-request-projection-clock cached limit))
       (start (ts-lpos-launched-state rst rx prior)))
  (implies (natp k)
    (equal (ts-row-replay (ts-fb-ticks k 0 pins) start) (ts-mp-state-at k pins start))))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
        (n (ts-lpos-request-projection-clock cached limit)) (k 0) (prior (ts-lpos-launched-state rst rx prior))))
  :expand ((ts-mp-state-at 0 pins (ts-lpos-launched-state rst rx prior)))
  :in-theory (union-theories '(acl2::unicity-of-0 fix-of-number (:compound-recognizer acl2::natp-compound-recognizer)
    (:e natp) (:e zp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-the-accepted-request-schedule-splits-before-the-sampler
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (k (ts-lpos-request-projection-clock cached limit)) (tail (nthcdr k pins))
        (body (ts-fb-ticks k 0 pins)) (st (ts-mp-state-at k pins start))
        (ref (ts-fj-layer-state 24 4 limit (ts-lpos-request-projection-ram limit tape) tape))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (ts-lpos-request-precursor-p rst rx prior regs cached pins)
                 (ts-nc-live-window-p end pins start))
   (and (equal (ts-row-replay body start) st)
        (ts-ref-x-ram-agrees-p st ref tape) (ts-src-input-vector-agrees-p 55 st ref tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 limit limit) (nth 0 tail) st)
        (ts-nc-live-window-p 690146 tail st)
        (ts-run-before-head-p (ts-run-initial cached limit) (append body (ts-fb-ticks 424864 0 tail)))
        (ts-run-contacts-p (append body (ts-fb-ticks 424864 0 tail)) start))))
 :hints (("Goal" :use (
    ts-lpos-the-accepted-request-length-and-clock-cuts
    (:instance ts-lpos-request-prefix-cuts-its-fitted-history (limit (ts-lpos-request-limit regs)))
    (:instance ts-lpos-request-prefix-reaches-the-fitted-projection-state (limit (ts-lpos-request-limit regs)))
    ts-lpos-an-accepted-step-delivers-the-fifth-layer-projection-vectors-at-the-request-clock
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (n 690146)
       (k (ts-lpos-request-projection-clock cached (ts-lpos-request-limit regs)))
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-lprob-suffix-first-pin (n (ts-lpos-request-projection-clock cached (ts-lpos-request-limit regs)))))
   :in-theory (union-theories '(ts-lpos-request-commit-clock ts-lpos-request-precursor-p
      (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-request-serialize-seed-history
 (let* ((k (ts-lpos-request-projection-clock cached limit))
        (body (ts-fb-ticks k 0 pins)) (raw (nthcdr k pins)))
  (implies (natp k)
   (equal (append (append serial-prefix (cons (list rst rx) body)) (ts-fb-ticks 689056 0 raw))
          (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))))
 :hints (("Goal" :use (ts-lpos-request-prefix-cuts-its-fitted-history)
  :in-theory (union-theories '(ts-lpos-request-serial-history ts-tailframe-append-associative binary-append
     car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-an-accepted-live-step-writes-the-same-token-and-generator-as-fresh-sampling
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit)) (rom (acl2::stories260k-fixed-rom))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset history reset))
        (last-edge (ts-mp-env-at (1- end) pins start)) (out (ts-mp-state-at end pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins)
        (ts-nc-live-window-p end pins start))
   (and (equal (svex-eval (ts-cdf-commit-form) last-edge) 1)
        (equal (svex-eval (ts-lpos-tape-write-contact) last-edge) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) last-edge) (ts-last-stored-generator out))
               (acl2::ts-fresh-sample rom tape words))
        (equal (ts-last-stored-seed out)
               (ts-last-stored-seed (ts-mp-state-at (ts-lpos-request-draw-clock cached limit) pins start))))))
 :hints (("Goal" :use
  ((:instance ts-lpos-the-accepted-request-length-and-clock-cuts
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
   (:instance ts-lpos-the-accepted-request-schedule-splits-before-the-sampler
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
   (:instance ts-lpos-executing-the-terminal-position-from-its-prefix-is-the-full-executable-transformer)
   (:instance ts-lpos-request-serialize-seed-history (limit (ts-lpos-request-limit regs)))
   (:instance ts-lpos-the-terminal-executable-score-vector-matches-fresh-sampling
       (words (ts-history-words-from-reset (ts-lpos-request-serial-history serial-prefix rst rx cached (ts-lpos-request-limit regs) pins)
                   (ts-row-state-after powerup (list 0 first-rx)))))
   (:instance ts-tailbus-an-accepted-step-supplies-all-post-launch-protocol-inputs-for-the-trained-token-and-generator-successor
      (pos (ts-lpos-request-limit regs)) (ram (ts-lpos-request-projection-ram (ts-lpos-request-limit regs) tape))
      (body-prefix (ts-fb-ticks (ts-lpos-request-projection-clock cached (ts-lpos-request-limit regs)) 0 pins))
      (raw (nthcdr (ts-lpos-request-projection-clock cached (ts-lpos-request-limit regs)) pins))))
  :in-theory (union-theories '(ts-lpos-launched-state ts-lpos-request-draw-clock ts-lpos-request-commit-clock
       ts-lpos-request-entry-p ts-lpos-request-limit ts-lpos-tape-write-contact
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
       acl2::commutativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number
       (:compound-recognizer acl2::natp-compound-recognizer)
       posp natp len (:e zp) (:e nfix) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
