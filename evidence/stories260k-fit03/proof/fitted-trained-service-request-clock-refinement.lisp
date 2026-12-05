; Clock-by-clock refinement of a reached accepted request and the tape geometry invariant.

(in-package "SV")

(include-book "fitted-trained-service-completion-edge-and-held-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (include-book "std/lists/nth" :dir :system))

(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-indexed-schedule-prefixes-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins))
          (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins)
           :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
 (implies (natp n)
   (equal (ts-row-replay (ts-fb-ticks n 0 pins) prior)
          (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp acl2::fix fix-of-number acl2::unicity-of-0 (:e zp) (:e natp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))

(local (defthmd ts-lpos-prefix-clock-natural
 (implies (and (natp pos) (natp n))
   (natp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
     :in-theory (e/d (ts-lpos-prefix-clock ts-lpos-one-position-clock-is-linear-in-causal-length natp zp)
       (ts-lpos-end-clock))))))

(local (defthmd ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
 (equal (ts-lpos-request-before-scoring-clock cached limit)
        (+ (ts-kfinal-request-last-layer-clock cached limit) 14480))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-last-layer-clock ts-lpos-request-before-scoring-clock
       ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock
       ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-a-position-clock-is-natural-for-every-causal-position
 (implies (unsigned-byte-p 7 limit)
   (natp (ts-lpos-end-clock limit)))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
 (let ((k (ts-lpos-prefix-clock cached (- limit cached))))
   (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
     (and (natp k) (natp (+ k 520)) (<= 520 (ts-lpos-end-clock limit)))))
 :hints (("Goal" :use ((:instance ts-lpos-prefix-clock-natural (pos cached) (n (- limit cached))))
   :in-theory (union-theories '(ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-the-scoring-cut-follows-the-full-last-tape-position
 (let* ((k (ts-lpos-request-terminal-clock cached limit))
        (end (ts-kfinal-request-last-layer-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit)))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (and (natp k) (natp end) (natp (+ k 520)) (<= (+ k 520) score) (<= end score)
        (equal score (+ k (ts-lpos-end-clock limit) 14480)))))
 :hints (("Goal" :use (ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
                       ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
                       ts-kfinal-a-position-clock-is-natural-for-every-causal-position)
   :in-theory (union-theories '(ts-lpos-request-terminal-clock ts-kfinal-request-last-layer-clock
       natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       acl2::associativity-of-+ acl2::fold-consts-in-+ (:e binary-+) (:e <) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-the-accepted-clock-cuts-for-scoring-and-draw
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit))
        (commit (ts-lpos-request-commit-clock cached limit)))
  (and (equal score (+ 4096 clear)) (equal draw (+ 268288 clear))
       (equal draw (+ 264192 score)) (equal commit (+ 1090 draw))))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
      ts-lpos-request-before-scoring-clock ts-lpos-request-draw-clock ts-lpos-request-commit-clock
      ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-service-the-accepted-clock-cuts-are-natural
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit)))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (and (natp clear) (natp score) (natp draw))))
 :hints (("Goal" :use (ts-service-the-accepted-clock-cuts-for-scoring-and-draw
                         ts-service-the-scoring-cut-follows-the-full-last-tape-position)
   :in-theory (union-theories '(ts-kfinal-request-clearing-clock natp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-sampled-nth-simplifies-only-on-a-constructed-list
 (equal (nth n (cons x xs)) (if (zp n) x (nth (1- n) xs)))
 :hints (("Goal" :expand ((nth n (cons x xs))) :in-theory (enable nth)))))

(local (defthmd ts-sampled-clock-an-ordinary-running-interface-has-no-token
 (implies (and (integerp (nth 5 model)) (< 1 (nth 5 model)))
   (equal (ts-sampled-clock-interface pin model)
          (ts-service-model-core-row (car pin) (cadr pin) t nil 0)))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-interface ts-service-model-core-row nfix posp
        (:e integerp) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-an-accepted-running-edge-before-the-selection-scan-matches-the-reference
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (draw (ts-lpos-request-draw-clock cached limit))
        (pin (nth n pins)) (out (ts-mp-state-at n pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (<= n (+ draw 66)) (ts-nc-live-window-p n pins start)
                (ts-qn-bits-p pin) (integerp (nth 5 model)) (< 1 (nth 5 model))
                (ts-link-agreement-p (cons pin rest) out (nth 0 model) (nth 1 model) (nth 2 model)))
   (ts-sampled-clock-current-controls-agree-p pin out model)))
 :hints (("Goal" :cases ((<= n (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))  )
   :use (
    (:instance ts-service-an-accepted-request-is-active-at-each-reached-clock-through-draw
      (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-service-the-accepted-draw-and-product-clocks-have-active-serial-controls
      (n (- n (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))))
    (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
    (:instance ts-issue-the-request-entry-has-legal-start-and-limit
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-sampled-clock-an-ordinary-running-interface-has-no-token (pin (nth n pins)))
    (:instance ts-sampled-clock-the-reference-interface-has-the-parser-types
        (pin (nth n pins))
        (prior (ts-mp-state-at n pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
    (:instance ts-sampled-clock-a-running-request-agrees-on-the-current-edge-before-completion
        (pin (nth n pins))
        (prior (ts-mp-state-at n pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
   :in-theory (union-theories '(ts-mp-env-at ts-qn-env natp posp nfix fix-of-number
        acl2::unicity-of-0 acl2::commutativity-of-+ acl2::commutativity-2-of-+
        acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::inverse-of-+
        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-an-accepted-selection-prefix-before-commit-matches-the-reference
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (draw (ts-lpos-request-draw-clock cached limit))
        (i (+ draw 66 n))
        (pin (nth i pins)) (out (ts-mp-state-at i pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (< n 1023) (ts-nc-live-window-p i pins start)
                (ts-qn-bits-p pin) (integerp (nth 5 model)) (< 1 (nth 5 model))
                (ts-link-agreement-p (cons pin rest) out (nth 0 model) (nth 1 model) (nth 2 model)))
   (ts-sampled-clock-current-controls-agree-p pin out model)))
 :hints (("Goal" :use (
    ts-service-the-accepted-selection-frontier-has-the-original-busy-phase-and-row
    (:instance ts-sampled-clock-a-selection-edge-refines-the-independent-service
        (pin (nth (+ (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 66 n) pins))
        (prior (ts-mp-state-at (+ (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 66 n) pins
                 (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
   :in-theory (union-theories '(ts-mp-env-at posp natp
        (:e natp) (:e integerp) (:e equal) (:e <) (:e unsigned-byte-p) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-clock-tape-geometry-p (model)
 (let* ((tape (nth 3 model)) (cached (nth 4 model)) (length (len tape)))
  (and (true-listp tape) (<= length 129) (equal (nth 5 (nth 1 model)) length)
       (unsigned-byte-p 7 cached)
       (if (zp length) (equal cached 0) (< cached length))
       (implies (posp (nth 5 model)) (<= length 128)))))

(local (defthmd ts-sampled-clock-a-tape-extension-has-room-in-the-parser-length
 (implies (natp n)
  (and (implies (<= n 128) (equal (loghead 8 (1+ n)) (1+ n)))
       (implies (<= n 128) (< (loghead 7 n) (1+ n)))))
 :hints (("Goal" :cases ((equal n 128))
   :in-theory (union-theories '(acl2::loghead-identity unsigned-byte-p integer-range-p natp
            (:e <) (:e expt) (:e loghead) (:e equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sampled-clock-the-step-updates-the-cache-from-the-tape-count
 (implies (equal (nth 5 (nth 1 model)) (len (nth 3 model)))
  (equal (nth 4 (ts-sampled-clock-step pin model))
         (ts-launch-cache-after-packet
            (ts-link-packet-row (ts-sampled-clock-interface pin model) (nth 2 model))
            (nth 0 model) (nth 1 model) (nth 4 model))))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-step ts-launch-cache-after-packet ts-launch-next-cache member-equal
        ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons
        (:e member-equal) (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-clock-a-single-token-has-length-one
 (equal (len (list token)) 1)
 :hints (("Goal" :in-theory (enable len)))))

(defthmd ts-sampled-clock-the-independent-tape-length-and-cache-remain-bounded
 (implies (and (ts-sampled-clock-tape-geometry-p model) (natp (nth 5 model))
               (ts-service-binary-parser-inputs-p (ts-sampled-clock-interface pin model)
                          (nth 6 (nth 0 model)) (nth 1 model) (nth 2 model)))
          (ts-sampled-clock-tape-geometry-p (ts-sampled-clock-step pin model)))
 :hints (("Goal" :use (
       (:instance ts-sampled-parser-the-length-and-reply-match-the-reference-tape-action
           (row (ts-sampled-clock-interface pin model)) (transmitter (nth 2 model))
           (byte (nth 6 (nth 0 model))) (regs (nth 1 model)))
       (:instance ts-sampled-clock-visible-token-replies-use-the-fitting-completion-marker)
       (:instance ts-sampled-clock-a-tape-extension-has-room-in-the-parser-length (n (len (nth 3 model))))
       (:instance bitops::unsigned-byte-p-of-loghead
           (acl2::size1 7) (acl2::size 7) (acl2::i (len (nth 3 model)))))
   :in-theory (union-theories '(ts-sampled-clock-tape-geometry-p ts-sampled-clock-step ts-link-software-state-after
      ts-launch-packet-p posp nfix natp acl2::len-of-append acl2::true-listp-of-append
      ts-sampled-nth-simplifies-only-on-a-constructed-list ts-sampled-clock-a-single-token-has-length-one
      car-cons cdr-cons zp (:type-prescription len) (:e len) (:e true-listp) (:e member-equal) (:e zp)
      (:e expt) (:e unsigned-byte-p) (:e natp) (:e nfix) (:e binary-+) (:e integerp) (:e equal) (:e <))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-current-decoded-action-determines-the-next-cache
  (let* ((p (car pins)) (rst (car p)) (rx (cadr p)) (env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior p)))
         (packet (ts-link-packet-row (ts-link-core-row rst rx env) transmitter)))
    (implies (and (consp pins) (bitp rst) (bitp rx) (ts-link-core-inputs-p env) (ts-launch-agreement pins prior receiver regs transmitter cached))
       (equal (svex-eval (ts-launch-word 7 "cached" nil) after) (ts-launch-cache-after-packet packet receiver regs cached))))
  :hints (("Goal" :use (ts-service-current-core-and-registers-satisfy-the-clock-hypotheses
             (:instance ts-launch-cache-counter-is-the-decoded-cache-update (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
             (:instance ts-uart-reference-receiver-supplies-the-parser-step (rst (caar pins)) (rx (cadar pins)))
             (:instance ts-packet-model-registers-classify-the-reference-byte (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior))
                        (receiver (s14-rx-decode (s14-fitted-receiver-view prior))))
             (:instance ts-launch-reading-a-counter-observes-the-preceding-write (name "cached") (width 7)
                        (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
             (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins))))
      :in-theory (union-theories '(ts-launch-agreement ts-link-agreement-p ts-launch-cache-after-packet
               ts-launch-tape-length-is-the-independent-parsers-sixth-register ts-link-three-core-controls-and-transmitter-supply-the-command-row
               endp (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-matched-edge-maintains-launch-agreement
 (let* ((pin (car pins)) (next (ts-sampled-clock-step pin model)))
  (implies (and (consp pins) (ts-sampled-clock-current-controls-agree-p pin prior model)
                (equal (nth 5 (nth 1 model)) (len (nth 3 model)))
                (ts-launch-agreement pins prior (nth 0 model) (nth 1 model) (nth 2 model) (nth 4 model)))
   (ts-launch-agreement (cdr pins) (ts-row-state-after prior pin)
                   (nth 0 next) (nth 1 next) (nth 2 next) (nth 4 next))))
 :hints (("Goal" :use (
     (:instance ts-sampled-clock-the-current-decoded-action-determines-the-next-cache
        (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)) (cached (nth 4 model)))
     (:instance ts-sampled-clock-matched-controls-preserve-the-uart-state-and-pin)
     (:instance ts-sampled-clock-a-matched-edge-preserves-the-decoded-command)
     (:instance ts-service-one-typed-edge-matches-the-fitted-wire-and-next-serial-state
        (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)))
     (:instance ts-sampled-clock-the-step-updates-the-cache-from-the-tape-count (pin (car pins)))
     (:instance ts-launch-cache-update-fits-its-seven-bit-register (cached (nth 4 model))
        (action (ts-sampled-clock-packet-kind (car pins) model)) (length (nth 5 (nth 1 model))))
     (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins)))
     (:instance ts-launch-idle-fault-invariant-is-preserved-physically
        (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins))))
   :in-theory (union-theories '(ts-launch-agreement ts-launch-cache-after-packet ts-sampled-clock-packet-kind
       ts-sampled-clock-current-controls-agree-p endp car-cons cdr-cons (:e consp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-matched-prefixes-compose-on-the-same-physical-history
 (let ((fitted-middle (ts-row-replay first prior))
       (model-middle (ts-sampled-clock-final first model)))
  (equal (ts-sampled-clock-controls-agree-p (append first rest) prior model)
         (and (ts-sampled-clock-controls-agree-p first prior model)
              (ts-sampled-clock-controls-agree-p rest fitted-middle model-middle))))
 :hints (("Goal" :induct (ts-sampled-clock-controls-agree-p first prior model)
    :in-theory (union-theories '((:induction ts-sampled-clock-controls-agree-p)
        ts-sampled-clock-controls-agree-p ts-row-replay ts-sampled-clock-final
        binary-append endp car-cons cdr-cons (:e consp) (:e endp) (:e car) (:e cdr) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess))))

(defthmd ts-sampled-clock-held-generator-prefixes-compose-on-the-same-reference-history
 (let ((model-middle (ts-sampled-clock-final first model)))
  (equal (ts-sampled-clock-holds-generator-p (append first rest) model)
         (and (ts-sampled-clock-holds-generator-p first model)
              (ts-sampled-clock-holds-generator-p rest model-middle))))
 :hints (("Goal" :induct (ts-sampled-clock-holds-generator-p first model)
    :in-theory (union-theories '((:induction ts-sampled-clock-holds-generator-p)
        ts-sampled-clock-holds-generator-p ts-sampled-clock-final binary-append
        endp car-cons cdr-cons (:e consp) (:e endp) (:e car) (:e cdr) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess))))

(defthmd ts-sampled-clock-seed-words-at-any-held-suffix-equal-the-fitted-prefix-words
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (start (ts-sampled-clock-start))
        (middle (ts-sampled-clock-final before start))
        (end (ts-sampled-clock-final (append before suffix) start)))
  (implies (and (bitp first-rx)
                (ts-link-agreement-p before reset (nth 0 start) (nth 1 start) (nth 2 start))
                (ts-sampled-clock-controls-agree-p (append before suffix) reset start)
                (ts-sampled-clock-holds-generator-p suffix middle))
    (equal (ts-packet-generator-words (reverse (nth 6 end)))
           (ts-history-words-from-reset before reset))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-matched-prefixes-compose-on-the-same-physical-history
       (first before) (rest suffix) (prior (ts-row-state-after powerup (list 0 first-rx))) (model (ts-sampled-clock-start)))
    ts-sampled-clock-generator-words-stay-fixed-through-a-held-suffix
    (:instance ts-sampled-clock-reference-generator-matches-the-fitted-serial-evidence (pins before)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-clock-append-is-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))

(defthmd ts-sampled-clock-the-accepted-draw-words-match-the-held-reference-history
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (start (ts-sampled-clock-start))
        (request-start (append serial-prefix (list (list rst rx))))
        (draw (ts-lpos-request-draw-clock cached limit))
        (draw-history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (elapsed-history (append request-start (ts-fb-ticks n 0 pins)))
        (model (ts-sampled-clock-final elapsed-history start)))
  (implies (and (bitp first-rx) (natp draw) (natp n) (<= draw n)
                (ts-link-agreement-p draw-history reset (nth 0 start) (nth 1 start) (nth 2 start))
                (ts-sampled-clock-controls-agree-p elapsed-history reset start)
                (ts-sampled-clock-holds-generator-p
                   (ts-fb-ticks n 0 pins) (ts-sampled-clock-final request-start start)))
    (equal (ts-history-words-from-reset draw-history reset)
           (ts-packet-generator-words (reverse (nth 6 model))))))
 :hints (("Goal" :use (
    (:instance ts-issue-indexed-schedule-prefixes-join
       (a (ts-lpos-request-draw-clock cached limit))
       (b (- n (ts-lpos-request-draw-clock cached limit))) (k 0))
    (:instance ts-sampled-clock-held-generator-prefixes-compose-on-the-same-reference-history
       (first (ts-fb-ticks (ts-lpos-request-draw-clock cached limit) 0 pins))
       (rest (ts-fb-ticks (- n (ts-lpos-request-draw-clock cached limit))
                        (ts-lpos-request-draw-clock cached limit) pins))
       (model (ts-sampled-clock-final (append serial-prefix (list (list rst rx))) (ts-sampled-clock-start))))
    (:instance ts-sampled-clock-final-and-packets-compose-over-adjacent-pin-histories
       (first (append serial-prefix (list (list rst rx))))
       (rest (ts-fb-ticks (ts-lpos-request-draw-clock cached limit) 0 pins))
       (model (ts-sampled-clock-start)))
    (:instance ts-sampled-clock-seed-words-at-any-held-suffix-equal-the-fitted-prefix-words
       (before (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
       (suffix (ts-fb-ticks (- n (ts-lpos-request-draw-clock cached limit))
                          (ts-lpos-request-draw-clock cached limit) pins))))
   :in-theory (union-theories '(ts-lpos-request-serial-history binary-append ts-sampled-clock-append-is-associative
       car-cons cdr-cons natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::inverse-of-+
       (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e binary-append))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-reached-accepted-edge-matches-the-reference-until-the-deadline
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (observer (ts-sampled-clock-start))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit))
        (pin (nth n pins)) (out (ts-mp-state-at n pins start))
        (request-start (append serial-prefix (list (list rst rx))))
        (reached (ts-fb-ticks n 0 pins))
        (elapsed-history (append request-start reached))
        (model (ts-sampled-clock-final elapsed-history observer))
        (draw-history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins)))
  (implies (and (bitp first-rx)
                (ts-sampled-clock-controls-agree-p elapsed-history reset observer)
                (ts-link-core-history-p serial-prefix reset)
                (ts-link-agreement-p draw-history reset (nth 0 observer) (nth 1 observer) (nth 2 observer))
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-sampled-clock-holds-generator-p reached (ts-sampled-clock-final request-start observer))
                (natp n) (< n end) (ts-nc-live-window-p n pins start)
                (ts-qn-bits-p pin) (equal (nth 5 model) (- end n)) (equal (nth 3 model) tape)
                (ts-link-agreement-p (cons pin rest) out (nth 0 model) (nth 1 model) (nth 2 model)))
   (ts-sampled-clock-current-controls-agree-p pin out model)))
 :hints (("Goal" :cases ((<= n (+ 66 (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs))))
                         (equal n (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))))
   :use (
    (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
    (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
    (:instance ts-issue-the-request-entry-has-legal-start-and-limit
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-service-an-accepted-running-edge-before-the-selection-scan-matches-the-reference
       (model (ts-sampled-clock-final (append (append serial-prefix (list (list rst rx))) (ts-fb-ticks n 0 pins)) (ts-sampled-clock-start))))
    (:instance ts-service-an-accepted-selection-prefix-before-commit-matches-the-reference
       (n (- n (+ 66 (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))))
       (model (ts-sampled-clock-final (append (append serial-prefix (list (list rst rx))) (ts-fb-ticks n 0 pins)) (ts-sampled-clock-start))))
    (:instance ts-service-the-accepted-final-edge-supplies-the-reference-serial-payload
       (model (ts-sampled-clock-final (append (append serial-prefix (list (list rst rx))) (ts-fb-ticks n 0 pins)) (ts-sampled-clock-start))))
    (:instance ts-sampled-clock-the-accepted-draw-words-match-the-held-reference-history
       (limit (ts-lpos-request-limit regs))))
   :in-theory (union-theories '(natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
      acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
      acl2::inverse-of-+ acl2::distributivity-of-minus-over-+
      (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-the-indexed-score-prefix-has-the-exact-length
 (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
    :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

(local (defthmd ts-service-deadline-replay-is-clock-replay
 (equal (ts-deadline-state-after history prior) (ts-row-replay history prior))
 :hints (("Goal" :induct (ts-row-replay history prior)
  :in-theory (union-theories '(ts-row-replay ts-deadline-state-after) (theory 'minimal-theory))))))

(local (defthmd ts-service-deadline-head-state-has-vocabulary-pc
 (implies (equal (ts-body-state env) (ts-deadline-head-state limit))
   (equal (svex-eval (ts-launch-observe :pc) env) 99))
 :hints (("Goal" :in-theory (union-theories '(ts-deadline-head-state ts-body-state ts-launch-observe
       ts-head-clock-field ts-control-core-busy-form cons-equal car-cons cdr-cons)
      (theory 'minimal-theory))))))

(local (defthmd ts-service-the-entry-supplies-the-accepted-launch-and-clock-bounds
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
   (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
        (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use (ts-issue-the-request-entry-has-legal-start-and-limit)
   :in-theory (union-theories '(ts-lpos-request-entry-p) (theory 'minimal-theory))))))

(local (defthmd ts-service-the-precursor-supplies-the-qualified-deadline-replay
 (let* ((limit (ts-lpos-request-limit regs))
        (history (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins)))
  (implies (ts-lpos-request-precursor-p rst rx prior regs cached pins)
   (ts-run-contacts-p history (ts-lpos-launched-state rst rx prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-request-precursor-p) (theory 'minimal-theory))))))
(local (defthmd ts-service-a-positive-indexed-work-prefix-has-a-first-clock
 (implies (posp n) (consp (ts-fb-ticks n 0 pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n 0 pins))
   :in-theory (union-theories '(posp zp (:e consp) (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-service-the-precursor-has-the-model-activity-guard
 (let* ((limit (ts-lpos-request-limit regs))
        (history (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins)))
  (implies (ts-lpos-request-precursor-p rst rx prior regs cached pins)
     (ts-run-before-head-p (ts-run-initial cached limit) history)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-request-precursor-p) (theory 'minimal-theory))))))

(defthmd ts-service-the-reached-scoring-state-has-the-vocabulary-pc
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (env (ts-qn-env nil (ts-mp-state-at score pins start))))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p score pins start))
   (equal (svex-eval (ts-launch-observe :pc) env) 99)))
 :hints (("Goal" :use (
     ts-service-the-entry-supplies-the-accepted-launch-and-clock-bounds
     ts-service-the-precursor-supplies-the-qualified-deadline-replay
     ts-service-the-precursor-has-the-model-activity-guard
     (:instance ts-service-a-positive-indexed-work-prefix-has-a-first-clock
        (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
     ts-service-the-reached-scoring-boundary-has-the-pre-scoring-control-history
     (:instance ts-lpos-the-sampled-request-has-the-modeled-scoring-deadline (limit (ts-lpos-request-limit regs)))
     (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
     (:instance ts-service-the-indexed-score-prefix-has-the-exact-length
        (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))) (k 0))
     (:instance ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock
        (first cached) (limit (ts-lpos-request-limit regs)))
     (:instance ts-deadline-scoring-starts-at-the-closed-form-model-clock
        (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
     (:instance ts-deadline-terminal-pins-leave-the-observed-cursor-unchanged
        (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
        (prior (ts-lpos-launched-state rst rx prior))
        (next-rst nil) (next-rx nil))
     (:instance ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
        (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-service-deadline-head-state-has-vocabulary-pc
        (limit (ts-lpos-request-limit regs))
        (env (ts-qn-env nil (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                            pins (ts-lpos-launched-state rst rx prior))))))
   :in-theory (union-theories '(ts-lpos-request-limit ts-lpos-launched-state ts-deadline-from-range ts-service-deadline-replay-is-clock-replay
       ts-mp-env-at ts-qn-env ts-body-current ts-head-clock-position ts-head-clock-pack-position
       posp natp unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e binary-*) (:e unsigned-byte-p))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))



(defun ts-service-head-opcode-check (actual)
 (ts-qd-selected (m5d-vg-test '=== (ts-launch-observe :pc) 99)
   (if actual (car (ts-body-decoder)) 6)))

(ts-factor-compare (ts-service-head-opcode-check t) (ts-service-head-opcode-check nil)
                   ts-service-vocabulary-opcode-is-the-fixed-mac)

(local (defthmd ts-service-the-vocabulary-cursor-decodes-the-known-mac-op
 (implies (equal (svex-eval (ts-launch-observe :pc) env) 99)
   (equal (ts-engine-op env) 6))
 :hints (("Goal" :use (ts-service-vocabulary-opcode-is-the-fixed-mac)
   :in-theory (union-theories '(ts-service-head-opcode-check ts-engine-op
        ts-kpage-known-equality ts-kpage-select-true ts-row-eval-of-integer (:e integerp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-the-running-vocabulary-coordinate-has-no-pending-exponential-result
 (implies (equal (svex-eval (ts-launch-observe :pc) env) 99)
   (not (ts-exp-cursor-at-p 2 (ts-body-state env))))
 :hints (("Goal" :use (ts-service-the-vocabulary-cursor-decodes-the-known-mac-op ts-engine-op-is-the-program-opcode)
   :in-theory (union-theories '(ts-exp-cursor-at-p (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-the-scoring-program-uses-idle-engines-and-a-ready-lookup
 (implies (and (equal (svex-eval (ts-launch-observe :pc) env) 99)
          (ts-iter-agrees-p t env) (ts-iter-agrees-p nil env) (ts-exp-matches-p env))
   (and (ts-iter-engine-idle-p t env) (ts-iter-engine-idle-p nil env) (ts-dual-lut-idle env)))
 :hints (("Goal" :use (
      ts-service-the-vocabulary-cursor-decodes-the-known-mac-op
      ts-engine-op-is-the-program-opcode
      ts-service-the-running-vocabulary-coordinate-has-no-pending-exponential-result)
   :in-theory (union-theories '(ts-iter-agrees-p ts-iter-consistent-p ts-iter-model-active-p
       acl2::m5d-slow-age-status ts-iter-engine-idle-p ts-exp-matches-p ts-exp-state-ready-p ts-dual-lut-idle
       bitp unsigned-byte-p integer-range-p (:e expt) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fp-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fp-read-flag-form
 (equal (svex-eval (ts-div-flag fault nil) env)
        (4vec-concat 1 (svex-eval (ts-add-reg (ts-fp-path fault) nil) env) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-div-flag ts-launch-word ts-fp-path ts-add-reg s14-public-limit-term
    ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal))
    (theory 'minimal-theory))))))
(local (defthmd ts-fp-flag-does-not-depend-on-the-next-pin
 (implies (booleanp fault)
  (equal (svex-eval (ts-div-flag fault nil) (ts-qn-env p prior)) (ts-fp-old-flag fault prior)))
 :hints (("Goal" :cases (fault) :use ((:instance ts-fp-old-register-lookup (path (ts-fp-path fault))))
    :in-theory (union-theories '(booleanp ts-fp-read-flag-form ts-fp-old-flag (:e ts-fp-path)
      (:e ts-head-weight-path-compatible-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fp-the-safe-flag-predicate-reads-only-prior-registers
 (equal (ts-div-safe-flags-p (ts-qn-env p prior)) (ts-fp-safe-p prior))
 :hints (("Goal" :in-theory (union-theories '(ts-div-safe-flags-p ts-fp-safe-p ts-fp-flag-does-not-depend-on-the-next-pin
       (:e booleanp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-service-the-reached-scoring-boundary-prepares-both-engines-and-lookup
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (state (ts-mp-state-at score pins start)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p score pins start))
   (and (ts-fp-safe-p state) (ts-iter-initial-engines-p nil state) (ts-dual-lut-ready-p state))))
 :hints (("Goal" :use (
    ts-service-the-reached-scoring-state-has-the-vocabulary-pc
    (:instance ts-service-the-reached-accepted-body-keeps-the-engine-and-exponential-invariants
       (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
    (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
    ts-issue-the-request-entry-has-legal-start-and-limit
    (:instance ts-fp-flag-does-not-depend-on-the-next-pin
        (fault nil) (p nil)
        (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx prior))))
    (:instance ts-fp-flag-does-not-depend-on-the-next-pin
        (fault t) (p nil)
        (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx prior))))
    (:instance ts-service-the-scoring-program-uses-idle-engines-and-a-ready-lookup
        (env (ts-qn-env nil (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                         pins (ts-lpos-launched-state rst rx prior))))))
   :in-theory (union-theories '(ts-div-flags-at-p ts-div-safe-flags-p ts-fp-safe-p
       ts-iter-engines-match-p ts-iter-initial-engines-p ts-exp-at-p ts-dual-lut-ready-p ts-qn-env
       ts-fp-flag-does-not-depend-on-the-next-pin car-cons cdr-cons
       (:e booleanp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
