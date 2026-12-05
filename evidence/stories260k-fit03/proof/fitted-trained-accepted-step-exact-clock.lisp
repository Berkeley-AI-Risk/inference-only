; Establish the exact pre-scoring clock and derive the fitted control schedule from engine contacts.
(in-package "SV")
(include-book "fitted-trained-accepted-live-step-fresh-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd ts-fb-length (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))


(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))

(local (defthmd ts-lpos-prefix-clock-formula
 (implies (and (natp pos) (natp n))
  (equal (ts-lpos-prefix-clock pos n)
         (+ (* 2656040 n) (* 12160 pos n) (* 6080 n (1- n)))))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
    :in-theory (e/d (ts-lpos-prefix-clock ts-lpos-one-position-clock-is-linear-in-causal-length natp zp)
      (ts-lpos-end-clock))))))

(local (defthmd ts-lpos-the-terminal-scoring-deadline-includes-the-14480-final-normalization-and-clear-clocks
 (implies (and (natp cached) (natp limit) (<= cached limit))
   (equal (ts-lpos-request-before-scoring-clock cached limit)
      (+ (ts-lpos-prefix-clock cached (1+ (- limit cached))) 14480)))
 :hints (("Goal" :cases ((and (natp cached) (natp limit) (<= cached limit)))
  :in-theory (enable ts-lpos-request-before-scoring-clock ts-lpos-request-projection-clock
    ts-lpos-request-terminal-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock ts-lfront-layer-clock
    ts-lpos-fifth-normalizer-clock ts-lpos-prefix-clock-formula natp)))))

(defthmd ts-lpos-the-sampled-request-has-the-modeled-scoring-deadline
 (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
  (equal (ts-lpos-request-before-scoring-clock cached limit) (ts-deadline-clocks cached limit)))
 :hints (("Goal" :use (
     ts-lpos-the-terminal-scoring-deadline-includes-the-14480-final-normalization-and-clear-clocks
     (:instance ts-lpos-prefix-clock-formula (n (1+ (- limit cached))) (pos cached)))
  :in-theory (union-theories '(ts-deadline-clocks unsigned-byte-p integer-range-p natp
      (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-prefix-clock-natural
 (implies (and (natp pos) (natp n))
   (natp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
     :in-theory (e/d (ts-lpos-prefix-clock ts-lpos-one-position-clock-is-linear-in-causal-length natp zp)
       (ts-lpos-end-clock))))))

(defthmd ts-lpos-the-request-clock-is-positive
 (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (posp (ts-lpos-request-before-scoring-clock cached limit)))
 :hints (("Goal" :use (
   ts-lpos-the-terminal-scoring-deadline-includes-the-14480-final-normalization-and-clear-clocks
   (:instance ts-lpos-prefix-clock-natural (pos cached) (n (1+ (- limit cached)))))
 :in-theory (union-theories '(posp natp unsigned-byte-p integer-range-p
      (:e expt) (:e <) (:e equal) (:e integerp)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lpos-the-sampled-clock-prefix-stays-before-scoring
 (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (ts-run-before-head-p (ts-run-initial cached limit) (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins)))
 :hints (("Goal" :use (
    ts-lpos-the-sampled-request-has-the-modeled-scoring-deadline ts-lpos-the-request-clock-is-positive
    (:instance ts-run-initial-range-is-in-the-program-domain (first cached))
    (:instance ts-deadline-count-is-the-difference-of-reference-budgets (s (ts-run-initial cached limit)))
    (:instance ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock (first cached))
    (:instance ts-fb-length (n (ts-lpos-request-before-scoring-clock cached limit)) (k 0))
    (:instance ts-deadline-a-prefix-within-the-count-stays-in-the-body
        (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins)) (s (ts-run-initial cached limit))))
  :in-theory (union-theories '(posp natp (:type-prescription ts-deadline-count) ts-deadline-from-range ts-run-initial nth car-cons cdr-cons
         (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+) (:e car) (:e cdr) (:e endp) (:e consp))
    (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-the-trimmed-clock-history-starts-at-the-first-input
 (implies (posp n)
   (equal (car (ts-fb-ticks n 0 pins)) (nth 0 pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n 0 pins))
  :in-theory (union-theories '(posp zp car-cons (:e zp) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-lpos-the-accepted-step-derives-all-pre-scoring-control-from-the-engine-contacts
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (clock (ts-lpos-request-before-scoring-clock cached limit))
        (history (ts-fb-ticks clock 0 pins)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-iter-contacts-p history start))
   (ts-lpos-request-precursor-p rst rx prior regs cached pins)))
 :hints (("Goal" :use (
    (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
    (:instance ts-lpos-the-sampled-clock-prefix-stays-before-scoring (limit (ts-lpos-request-limit regs)))
    (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
    (:instance ts-run-decoded-step-establishes-the-model-coordinate
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-iter-both-idle-engines-match-the-entry-from-the-decoded-step
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-iter-fitted-engines-supply-every-handshake-through-the-program-prefix
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)) (s (ts-run-initial cached (ts-lpos-request-limit regs)))))
  :in-theory (union-theories '(posp zp ts-lpos-request-entry-p ts-lpos-request-precursor-p ts-lpos-request-limit
       ts-lpos-launched-state ts-iter-initial-engines-p ts-lpos-the-trimmed-clock-history-starts-at-the-first-input
       bitops::unsigned-byte-p-of-loghead (:e integerp) (:e <) (:e nfix)
       (:e svex-eval) (:e equal) (:e natp) (:e zp) car-cons cdr-cons
       (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lpos-an-accepted-live-step-with-ready-engine-contacts-commits-the-fresh-sample
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit)) (rom (acl2::stories260k-fixed-rom))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset history reset))
        (last-edge (ts-mp-env-at (1- end) pins start)) (out (ts-mp-state-at end pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-iter-contacts-p (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins) start)
        (ts-nc-live-window-p end pins start))
   (and (equal (svex-eval (ts-cdf-commit-form) last-edge) 1)
        (equal (svex-eval (ts-lpos-tape-write-contact) last-edge) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) last-edge) (ts-last-stored-generator out))
               (acl2::ts-fresh-sample rom tape words))
        (equal (ts-last-stored-seed out)
               (ts-last-stored-seed (ts-mp-state-at (ts-lpos-request-draw-clock cached limit) pins start))))))
 :hints (("Goal" :use ((:instance ts-lpos-the-accepted-step-derives-all-pre-scoring-control-from-the-engine-contacts
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     ts-lpos-an-accepted-live-step-writes-the-same-token-and-generator-as-fresh-sampling)
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
