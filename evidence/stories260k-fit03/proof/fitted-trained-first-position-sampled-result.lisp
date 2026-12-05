; Join the first position's tape-to-layer proof to the exact sampled commit.
(in-package "SV")
(include-book "fitted-trained-first-position-five-layers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))


(defun ts-lpos0-commit-clock () (+ (ts-lpos0-fifth-projection-clock) 690146))
(defun ts-lpos0-draw-clock () (+ (ts-lpos0-fifth-projection-clock) 689056))
(defun ts-lpos0-phase-clock () (+ (ts-lpos0-fifth-projection-clock) 424864))
(defun ts-lpos0-sampler-prefix (prefix pins)
 (append prefix (ts-fb-ticks (ts-lpos0-fifth-projection-clock) 0 pins)))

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
(local (defthmd ts-lpos0-sampler-prefix-identity
 (equal (ts-row-replay (ts-lpos0-sampler-prefix prefix pins) reset)
    (ts-mp-state-at (ts-lpos0-fifth-projection-clock) pins (ts-row-replay prefix reset)))
 :hints (("Goal" :use (
   (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
       (n (ts-lpos0-fifth-projection-clock)) (k 0) (prior (ts-row-replay prefix reset))))
   :in-theory (union-theories '(ts-lpos0-sampler-prefix ts-head-logit-replay-of-appended-history
       (:e ts-lpos0-fifth-projection-clock) (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :expand ((ts-mp-state-at 0 pins (ts-row-replay prefix reset)))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos0-sampler-history-identity
 (equal (append (ts-lpos0-sampler-prefix prefix pins) (ts-fb-ticks 689056 0 (nthcdr (ts-lpos0-fifth-projection-clock) pins)))
        (append prefix (ts-fb-ticks (ts-lpos0-draw-clock) 0 pins)))
 :hints (("Goal" :use (
     (:instance ts-tailframe-shift-ticks (n 689056) (j 0) (k (ts-lpos0-fifth-projection-clock)))
     (:instance ts-tailframe-join (k 0) (a (ts-lpos0-fifth-projection-clock)) (b 689056)))
   :in-theory (union-theories '(ts-lpos0-sampler-prefix ts-tailframe-append-associative
      (:e ts-lpos0-fifth-projection-clock) (:e ts-lpos0-draw-clock) (:e natp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos0-position-program-is-the-same-five-layers
 (let ((rom (acl2::stories260k-fixed-rom)))
  (equal (acl2::tp-run-plan (acl2::tp-position 0) ram rom tape)
    (acl2::tp-run-plan (acl2::tp-layer 4 0) (ts-lpos0-fifth-layer-entry ram tape) rom tape)))
 :hints (("Goal" :use ((:instance acl2::s14-position-executes-embedding-then-five-real-layers
      (acl2::pos 0) (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :expand ((:free (ell st) (acl2::s14-run-layer-prefix 5 ell 0 st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 4 ell 0 st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 3 ell 0 st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 2 ell 0 st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 1 ell 0 st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 0 ell 0 st (acl2::stories260k-fixed-rom) tape)))
    :in-theory (union-theories '(ts-lpos0-fifth-layer-entry ts-qjoin-embedded (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos0-first-token-and-generator-successor-follow-from-the-original-tape-and-pin-history
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (entry (ts-row-replay prefix reset))
        (history (append prefix (ts-fb-ticks (ts-lpos0-draw-clock) 0 pins)))
        (rom (acl2::stories260k-fixed-rom)) (model (acl2::tp-run-plan (acl2::tp-position 0) ram rom tape))
        (scores (ts-head-maximum-reference-score-vector 0 model tape))
        (table (car (car (acl2::tp-get :exp rom))))
        (words (ts-history-words-from-reset history reset))
        (commit (ts-mp-env-at (1- (ts-lpos0-commit-clock)) pins entry))
        (after (ts-mp-state-at (ts-lpos0-commit-clock) pins entry)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
      (ts-lpos0-tape-p 0 pins entry tape) (ts-nc-live-window-p (ts-lpos0-commit-clock) pins entry)
      (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at (ts-lpos0-phase-clock) pins entry)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) commit) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") commit) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) commit) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
        (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at (ts-lpos0-draw-clock) pins entry))))))
 :hints (("Goal" :use (
    (:instance ts-lpos0-sampler-prefix-identity (reset (ts-row-state-after powerup (list 0 first-rx))))
    ts-lpos0-sampler-history-identity ts-lpos0-position-program-is-the-same-five-layers
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lpos0-commit-clock)) (i (ts-lpos0-fifth-layer-end-clock))
                  (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-lpos0-the-first-token-reaches-the-fifth-projection-with-the-executable-input-vectors (limit 0)
                  (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lpos0-fifth-projection-clock)) (n 690146)
                  (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-tailframe-the-entire-690146-clock-tail-writes-the-trained-token-and-the-exact-random-generator-successor
       (prefix (ts-lpos0-sampler-prefix prefix pins)) (raw (nthcdr (ts-lpos0-fifth-projection-clock) pins))
       (pos 0) (ram (ts-lpos0-fifth-layer-entry ram tape))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
      (:e ts-lpos0-fifth-projection-clock) (:e ts-lpos0-fifth-layer-end-clock) (:e ts-lpos0-commit-clock)
      (:e ts-lpos0-draw-clock) (:e ts-lpos0-phase-clock) (:e natp) (:e nfix) (:e <) (:e unsigned-byte-p)
      (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
