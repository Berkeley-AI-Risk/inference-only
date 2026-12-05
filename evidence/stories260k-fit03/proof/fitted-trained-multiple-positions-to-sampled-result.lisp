; Compose fitted positions and connect any terminal tape position to the sampled commit.
(in-package "SV")
(include-book "fitted-trained-position-cache-composition" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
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

(local (defthmd ts-lpos-tape-domain
 (implies (ts-lpos-tape-p pos limit pins prior ram tape)
  (and (unsigned-byte-p 7 pos) (natp pos) (unsigned-byte-p 7 limit) (<= pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-tape-p ts-ed-entry-p natp acl2::unsigned-byte-p-forward)
     (theory 'minimal-theory))))))

(local (defthmd ts-lpos-clock-arithmetic
 (implies (unsigned-byte-p 7 pos)
  (let* ((clock (ts-lfront-layer-clock pos)) (normalizer (ts-lpos-fifth-normalizer-clock pos))
         (end (ts-lpos-end-clock pos)) (proj (ts-lpos-fifth-projection-clock pos)))
   (and (natp normalizer) (natp end) (natp proj) (natp (* 4 clock))
        (<= normalizer end) (<= proj end) (<= (ts-lfront-output-clock pos) clock))))
 :hints (("Goal" :use (ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
   :in-theory (e/d (ts-lpos-fifth-normalizer-clock ts-lpos-end-clock ts-lpos-fifth-projection-clock natp)
                   (ts-lfront-layer-clock ts-lfront-output-clock))))))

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


(defun ts-lpos-prefix-clock (pos n)
 (if (zp n) 0 (+ (ts-lpos-end-clock pos) (ts-lpos-prefix-clock (1+ pos) (1- n)))))

(defun ts-lpos-model-prefix (n pos ram tape)
 (if (zp n) ram
  (ts-lpos-model-prefix (1- n) (1+ pos) (ts-lpos-model-output pos ram tape) tape)))

(defun ts-lpos-tape-words-p (n pos pins prior tape)
 (if (zp n) t
  (let ((k (ts-lpos-end-clock pos)))
    (and (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape))
         (ts-lpos-tape-words-p (1- n) (1+ pos) (nthcdr k pins) (ts-mp-state-at k pins prior) tape)))))

(local (defun ts-lpos-position-induct (n pos pins prior ram tape)
 (if (zp n) (list pos pins prior ram tape)
  (let ((k (ts-lpos-end-clock pos)))
    (ts-lpos-position-induct (1- n) (1+ pos) (nthcdr k pins) (ts-mp-state-at k pins prior)
       (ts-lpos-model-output pos ram tape) tape)))))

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

(local (defthmd ts-lpos-position-prefix-clock-cuts
 (let* ((k (ts-lpos-end-clock pos)) (rest (ts-lpos-prefix-clock (1+ pos) (1- n))))
  (implies (and (natp pos) (posp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
   (and (natp k) (natp rest) (natp (+ k 520)) (natp (+ rest 520))
        (natp (+ (ts-lpos-prefix-clock pos n) 520))
        (equal (+ k rest) (ts-lpos-prefix-clock pos n))
        (equal (+ k (+ rest 520)) (+ (ts-lpos-prefix-clock pos n) 520))
        (<= (+ k 520) (+ (ts-lpos-prefix-clock pos n) 520)))))
 :hints (("Goal" :use (ts-lpos-position-index-in-range ts-lpos-clock-arithmetic
      (:instance ts-lpos-prefix-clock-is-natural (pos (1+ pos)) (n (1- n))))
    :expand ((ts-lpos-prefix-clock pos n))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-the-first-step-of-an-intake-list-delivers-the-next-word
 (let* ((k (ts-lpos-end-clock pos)) (state (ts-mp-state-at k pins prior)) (tail (nthcdr k pins)))
  (implies (and (posp n) (ts-lpos-tape-words-p (1+ n) pos pins prior tape))
     (and (ts-lpos-tape-words-p n (1+ pos) tail state tape)
          (unsigned-byte-p 9 (nth (1+ pos) tape))
          (equal (ts-ti-word (1+ pos) state) (nth (1+ pos) tape)))))
 :hints (("Goal" :expand ((ts-lpos-tape-words-p (1+ n) pos pins prior tape)
      (ts-lpos-tape-words-p n (1+ pos) (nthcdr (ts-lpos-end-clock pos) pins)
           (ts-mp-state-at (ts-lpos-end-clock pos) pins prior) tape))
   :in-theory (union-theories '(posp natp zp acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0 (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-every-fitted-position-prefix-delivers-the-next-tape-entry-and-executable-cache
 (let ((k (ts-lpos-prefix-clock pos n)) (next (+ pos n)))
 (implies (and (natp n) (natp pos) (<= next limit) (unsigned-byte-p 7 limit)
       (ts-lpos-tape-p pos limit pins prior ram tape)
       (ts-lpos-tape-words-p (1+ n) pos pins prior tape)
       (ts-nc-live-window-p (+ k 520) pins prior))
   (ts-lpos-tape-p next limit (nthcdr k pins) (ts-mp-state-at k pins prior)
     (ts-lpos-model-prefix n pos ram tape) tape)))
 :hints (("Goal" :induct (ts-lpos-position-induct n pos pins prior ram tape)
    :in-theory (union-theories '((:induction ts-lpos-position-induct) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (
    ts-lpos-position-index-in-range ts-lpos-position-prefix-clock-cuts
    ts-lpos-the-first-step-of-an-intake-list-delivers-the-next-word ts-lpos-a-completed-position-supplies-the-next-tape-entry
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (+ (ts-lpos-prefix-clock pos n) 520)) (i (+ (ts-lpos-end-clock pos) 520)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (ts-lpos-end-clock pos)) (n (+ (ts-lpos-prefix-clock (1+ pos) (1- n)) 520))))
    :expand ((ts-lpos-model-prefix n pos ram tape))
    :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nthcdr-of-nthcdr
     acl2::nfix-when-natp acl2::nfix-when-not-natp acl2::commutativity-of-+ acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0 (:e binary-+)
     natp posp zp (:e equal) (:e nfix)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-lpos-prefix-clock pos 0)
      (ts-lpos-model-prefix 0 pos ram tape) (ts-mp-state-at 0 pins prior) (nthcdr 0 pins))
    :in-theory (union-theories '(natp zp acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
       (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


(defun ts-lpos-commit-clock (pos) (+ (ts-lpos-fifth-projection-clock pos) 690146))
(defun ts-lpos-draw-clock (pos) (+ (ts-lpos-fifth-projection-clock pos) 689056))
(defun ts-lpos-phase-clock (pos) (+ (ts-lpos-fifth-projection-clock pos) 424864))
(defun ts-lpos-sampler-prefix (pos prefix pins)
 (append prefix (ts-fb-ticks (ts-lpos-fifth-projection-clock pos) 0 pins)))

(local (defthmd ts-tailframe-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-tailframe-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-tailframe-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))
(local (defthmd ts-tailframe-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))
(local (defthmd ts-lpos-sampler-prefix-identity
 (implies (natp (ts-lpos-fifth-projection-clock pos))
 (equal (ts-row-replay (ts-lpos-sampler-prefix pos prefix pins) reset)
    (ts-mp-state-at (ts-lpos-fifth-projection-clock pos) pins (ts-row-replay prefix reset))))
 :hints (("Goal" :use (
   (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
       (n (ts-lpos-fifth-projection-clock pos)) (k 0) (prior (ts-row-replay prefix reset))))
   :in-theory (union-theories '(ts-lpos-sampler-prefix ts-head-logit-replay-of-appended-history
       acl2::unicity-of-0 acl2::commutativity-of-+ fix-of-number (:compound-recognizer acl2::natp-compound-recognizer) (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :expand ((ts-mp-state-at 0 pins (ts-row-replay prefix reset)))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-sampler-history-identity
 (implies (natp (ts-lpos-fifth-projection-clock pos))
 (equal (append (ts-lpos-sampler-prefix pos prefix pins) (ts-fb-ticks 689056 0 (nthcdr (ts-lpos-fifth-projection-clock pos) pins)))
        (append prefix (ts-fb-ticks (ts-lpos-draw-clock pos) 0 pins))))
 :hints (("Goal" :use (
     (:instance ts-tailframe-shift-ticks (n 689056) (j 0) (k (ts-lpos-fifth-projection-clock pos)))
     (:instance ts-tailframe-join (k 0) (a (ts-lpos-fifth-projection-clock pos)) (b 689056)))
   :in-theory (union-theories '(ts-lpos-sampler-prefix ts-tailframe-append-associative acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
      ts-lpos-draw-clock (:e natp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-lpos-sampler-clock-arithmetic-strict
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lpos-commit-clock pos)) (natp (ts-lpos-draw-clock pos)) (natp (ts-lpos-phase-clock pos))
       (< (ts-lpos-end-clock pos) (ts-lpos-commit-clock pos))
       (equal (+ (ts-lpos-fifth-projection-clock pos) 690145) (1- (ts-lpos-commit-clock pos)))))
 :hints (("Goal" :use (ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
    :in-theory (e/d (ts-lpos-commit-clock ts-lpos-draw-clock ts-lpos-phase-clock ts-lpos-end-clock
        ts-lpos-fifth-projection-clock ts-lfront-layer-clock natp) (ts-lpos-fifth-normalizer-clock ts-lfront-output-clock))))))

(defthmd ts-lpos-the-terminal-position-writes-its-executable-sampled-token-and-generator-successor
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (entry (ts-row-replay prefix reset))
        (history (append prefix (ts-fb-ticks (ts-lpos-draw-clock pos) 0 pins)))
        (rom (acl2::stories260k-fixed-rom)) (model (ts-lpos-model-output pos ram tape))
        (scores (ts-head-maximum-reference-score-vector pos model tape))
        (table (car (car (acl2::tp-get :exp rom))))
        (words (ts-history-words-from-reset history reset))
        (commit (ts-mp-env-at (1- (ts-lpos-commit-clock pos)) pins entry))
        (after (ts-mp-state-at (ts-lpos-commit-clock pos) pins entry)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
      (ts-lpos-tape-p pos pos pins entry ram tape) (ts-nc-live-window-p (ts-lpos-commit-clock pos) pins entry)
      (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at (ts-lpos-phase-clock pos) pins entry)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) commit) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") commit) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) commit) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
        (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at (ts-lpos-draw-clock pos) pins entry))))))
 :hints (("Goal" :use (
    (:instance ts-lpos-sampler-prefix-identity (reset (ts-row-state-after powerup (list 0 first-rx))))
    ts-lpos-sampler-history-identity ts-lpos-executable-position-ends-with-the-fifth-layer
    (:instance ts-lpos-tape-domain (limit pos) (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix
    ts-lpos-sampler-clock-arithmetic-strict
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lpos-commit-clock pos)) (i (ts-lpos-end-clock pos))
                  (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-lpos-the-fifth-projection-receives-the-executable-vectors-at-every-position (limit pos)
                  (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lpos-fifth-projection-clock pos)) (n 690146)
                  (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-tailframe-the-entire-690146-clock-tail-writes-the-trained-token-and-the-exact-random-generator-successor
       (prefix (ts-lpos-sampler-prefix pos prefix pins)) (raw (nthcdr (ts-lpos-fifth-projection-clock pos) pins))
       (ram (ts-lpos-fifth-layer-entry pos ram tape))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
      ts-lpos-commit-clock
      ts-lpos-draw-clock ts-lpos-phase-clock (:e natp) (:e nfix) (:e <) (:e unsigned-byte-p)
      acl2::commutativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:compound-recognizer acl2::natp-compound-recognizer) acl2::nfix-when-natp (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
