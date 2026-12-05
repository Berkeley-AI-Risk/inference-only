; Match committed tape length and fitted cache count to the extended executable service state.
(in-package "SV")
(include-book "fitted-trained-accepted-tape-commit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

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

(local (defthmd ts-lpos-sampler-clock-arithmetic-strict
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lpos-commit-clock pos)) (natp (ts-lpos-draw-clock pos)) (natp (ts-lpos-phase-clock pos))
       (< (ts-lpos-end-clock pos) (ts-lpos-commit-clock pos))
       (equal (+ (ts-lpos-fifth-projection-clock pos) 690145) (1- (ts-lpos-commit-clock pos)))))
 :hints (("Goal" :use (ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
    :in-theory (e/d (ts-lpos-commit-clock ts-lpos-draw-clock ts-lpos-phase-clock ts-lpos-end-clock
        ts-lpos-fifth-projection-clock ts-lfront-layer-clock natp) (ts-lpos-fifth-normalizer-clock ts-lfront-output-clock))))))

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


(local (defthmd ts-tailframe-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))

(local (defthmd ts-tape-request-commit-cuts-to-its-last-unchanged-tape-clock
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit)) (end (ts-lpos-request-commit-clock cached limit)))
  (and (equal (+ clear 4096) score) (equal (+ score 265281) (1- end))))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
        ts-lpos-request-before-scoring-clock ts-lpos-request-commit-clock ts-lpos-request-projection-clock
        ts-lpos-fifth-projection-clock ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-tape-accepted-window-bounds-the-last-tape-address-and-clock
 (let* ((limit (ts-lpos-request-limit regs)) (end (ts-lpos-request-commit-clock cached limit)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (posp end) (natp (1- end)) (unsigned-byte-p 8 (len tape))
         (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
         (equal (nth 5 regs) (len tape)))))
 :hints (("Goal" :use (ts-lpos-the-accepted-request-length-and-clock-cuts
      (:instance ts-tape-request-commit-cuts-to-its-last-unchanged-tape-clock (limit (ts-lpos-request-limit regs))))
   :in-theory (union-theories '(ts-lpos-request-entry-p unsigned-byte-p integer-range-p posp natp
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::fold-consts-in-+ fix-of-number
      (:type-prescription len) (:e equal) (:e expt)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-accepted-commit-edge-sees-the-full-original-tape
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit)) (i (1- end)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start)
        (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape))
    (and (ts-lpos-tape-snapshot-p 0 (1- (len tape)) (ts-mp-state-at i pins start) tape)
         (equal (svex-eval (ts-launch-word 8 "length" nil) (ts-mp-env-at i pins start)) (len tape))
         (ts-qn-bits-p (nth i pins)))))
 :hints (("Goal" :use (
     ts-tape-an-accepted-step-keeps-the-original-tape-through-the-last-precommit-clock
     (:instance ts-tape-accepted-window-bounds-the-last-tape-address-and-clock
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-tape-the-accepted-launch-preserves-the-initial-tape-and-length
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))) (q (nth 0 pins)))
     (:instance ts-tape-active-clocks-retain-both-the-original-tape-and-its-length
       (n (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))))
       (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
   :expand ((ts-nc-live-window-p (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)) pins
      (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (union-theories '(ts-mp-env-at ts-tailframe-zero zp posp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-length-of-an-appended-token
 (equal (len (append tape (list token))) (1+ (len tape)))
 :hints (("Goal" :induct (len tape) :in-theory (enable binary-append len)))))


(defun ts-tape-commit-gate ()
 (m5d-vg-all (list (m5d-vg-test '=== (ts-cdf-commit-form) 1)
    (m5d-vg-test '=== (ts-control-cancel-form) 0)
    (ts-head-clock-sized 8 (ts-launch-word 8 "length" nil)))))
(defun ts-tape-commit-length (next)
 (ts-qd-selected (ts-tape-commit-gate)
    (if next (ts-launch-word 8 "length" t)
      (s14-public-limit-term 8 (svex-call '+ (list (ts-launch-word 8 "length" nil) 1))))))
(defun ts-tape-commit-cache-index (next)
 (ts-qd-selected (ts-tape-commit-gate)
    (if next (ts-launch-word 7 "cached" t) (s14-public-limit-term 7 (ts-launch-word 8 "length" nil)))))
(ts-factor-compare (ts-tape-commit-length t) (ts-tape-commit-length nil)
                   ts-tape-fitted-commit-increments-length)
(ts-factor-compare (ts-tape-commit-cache-index t) (ts-tape-commit-cache-index nil)
                   ts-tape-fitted-commit-caches-the-old-length)


(local (defthmd ts-tape-defined-commit-activates-the-counter-check
 (implies (and (equal (svex-eval (ts-cdf-commit-form) env) 1)
      (equal (svex-eval (ts-control-cancel-form) env) 0)
      (unsigned-byte-p 8 (svex-eval (ts-launch-word 8 "length" nil) env)))
   (equal (svex-eval (ts-tape-commit-gate) env) 1))
 :hints (("Goal" :use ((:instance ts-product-clock-defined-size-makes-the-test-true
      (size 8) (form (ts-launch-word 8 "length" nil))))
    :in-theory (union-theories '(ts-tape-commit-gate m5d-vg-all ts-kpage-eval-bitand ts-kpage-known-equality
      ts-product-clock-defined-size-makes-the-test-true ts-row-eval-of-integer car-cons cdr-cons endp
      (:e natp) (:e endp) (:e 4vec-bitand) (:e consp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not-induct t))))

(local (defthmd ts-tape-the-commit-increment-is-the-eight-bit-successor
 (implies (integerp (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 8 (svex-call '+ (list form 1))) env)
          (loghead 8 (1+ (svex-eval form env)))))
 :hints (("Goal" :use ((:instance ts-head-clock-eval-width-increment (width 8)))
   :in-theory (union-theories '(ts-head-clock-increment (:e natp)) (theory 'minimal-theory))))))

(defthmd ts-tape-the-fitted-commit-carries-next-length-and-cached-prefix-count
 (let* ((before (ts-row-edge-env rst rx prior))
        (length (svex-eval (ts-launch-word 8 "length" nil) before))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 8 length)
        (equal (svex-eval (ts-cdf-commit-form) before) 1)
        (equal (svex-eval (ts-control-cancel-form) before) 0))
    (and (equal (svex-eval (ts-launch-word 8 "length" nil) after) (loghead 8 (1+ length)))
         (equal (svex-eval (ts-launch-word 7 "cached" nil) after) (loghead 7 length)))))
 :hints (("Goal" :use (
    (:instance ts-tape-defined-commit-activates-the-counter-check (env (ts-row-edge-env rst rx prior)))
    (:instance ts-tape-fitted-commit-increments-length (env (ts-row-edge-env rst rx prior)))
    (:instance ts-tape-fitted-commit-caches-the-old-length (env (ts-row-edge-env rst rx prior)))
    (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "length")))
    (:instance ts-launch-reading-a-counter-observes-the-preceding-write (width 7) (name "cached")))
   :in-theory (union-theories '(ts-tape-commit-length ts-tape-commit-cache-index ts-launch-word ts-parser-register-fields
      ts-kpage-select-true ts-tape-the-commit-increment-is-the-eight-bit-successor ts-launch-cache-slice-is-seven-low-bits
      unsigned-byte-p integer-range-p member-equal endp car-cons cdr-cons
      (:e endp) (:e expt) (:e member-equal) (:e consp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-kpass-cache-agreement-with-identical-ram-permits-a-tape-extension
 (implies (ts-kframe-cache-prefix-agrees-p cached 0 prior ram tape)
   (ts-kframe-cache-prefix-agrees-p cached 0 prior ram (append tape suffix)))
 :hints (("Goal" :use ((:instance ts-kframe-cache-prefix-agrees-p-necc (pos cached) (progressed 0)
  (value (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))
  (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))
  (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))
  (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))
  (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))))
  :expand ((ts-kframe-cache-prefix-agrees-p cached 0 prior ram (append tape suffix)))
  :in-theory (union-theories '(ts-latt-model-cache acl2::tp-read car-cons cdr-cons (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-tape-a-zero-cache-count-needs-no-fitted-cache-contents
 (ts-kframe-cache-prefix-agrees-p 0 0 prior ram tape)
 :hints (("Goal" :expand ((ts-kframe-cache-prefix-agrees-p 0 0 prior ram tape))
    :in-theory (union-theories '(ts-kframe-computed-address-p unsigned-byte-p integer-range-p
        (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-a-completed-cache-agrees-with-the-appended-tape-at-the-fitted-count
 (let* ((count (loghead 7 (len tape))) (extended (append tape (list token)))
        (ram (ts-lpos-model-prefix (len tape) 0 nil tape)))
  (implies (and (<= (len tape) 128) (ts-kframe-cache-prefix-agrees-p (len tape) 0 prior ram tape))
    (ts-kframe-cache-prefix-agrees-p count 0 prior (ts-lpos-model-prefix count 0 nil extended) extended)))
 :hints (("Goal" :cases ((equal (len tape) 128))
    :use (
      (:instance ts-kpass-cache-agreement-with-identical-ram-permits-a-tape-extension
        (cached (len tape)) (suffix (list token)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape)))
      (:instance ts-lpos-extending-the-tape-preserves-every-executable-prefix-computed-before-the-extension
        (n (len tape)) (pos 0) (ram nil) (suffix (list token))))
    :in-theory (union-theories '(ts-tape-a-zero-cache-count-needs-no-fitted-cache-contents
        acl2::loghead-identity unsigned-byte-p integer-range-p natp fix-of-number acl2::unicity-of-0
        (:type-prescription len) (:e loghead) (:e expt) (:e natp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-tape-length-successor-is-defined-within-the-service-capacity
 (implies (and (natp n) (<= n 128)) (equal (loghead 8 (1+ n)) (1+ n)))
 :hints (("Goal" :in-theory (union-theories '(acl2::loghead-identity unsigned-byte-p integer-range-p natp (:e expt))
     (theory 'minimal-theory))))))

(defthmd ts-tape-the-accepted-commit-records-the-new-length-and-executable-cache-prefix
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset history reset))
        (sample (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) tape words))
        (new-tape (append tape (list (car sample))))
        (count (loghead 7 (len tape))) (out (ts-mp-state-at end pins start)) (env (ts-qn-env q out)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start)
        (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape))
   (and (equal (svex-eval (ts-launch-word 8 "length" nil) env) (len new-tape))
        (equal (svex-eval (ts-launch-word 7 "cached" nil) env) count)
        (ts-lpos-tape-snapshot-p 0 (1- (len new-tape)) out new-tape)
        (ts-kframe-cache-prefix-agrees-p count 0 out (ts-lpos-model-prefix count 0 nil new-tape) new-tape))))
 :hints (("Goal" :use (
    ts-tape-an-accepted-live-step-appends-exactly-the-freshly-sampled-token
    (:instance ts-tape-length-successor-is-defined-within-the-service-capacity (n (len tape)))
    ts-kfinal-an-accepted-live-step-delivers-the-full-executable-cache-at-commit
    ts-tape-the-accepted-commit-edge-sees-the-full-original-tape
    ts-lpos-an-accepted-live-step-writes-the-same-token-and-generator-as-fresh-sampling
    (:instance ts-tape-accepted-window-bounds-the-last-tape-address-and-clock
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-tape-a-completed-cache-agrees-with-the-appended-tape-at-the-fitted-count
       (prior (ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)) pins
          (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
       (token (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) tape
            (ts-history-words-from-reset (ts-lpos-request-serial-history serial-prefix rst rx cached (ts-lpos-request-limit regs) pins)
               (ts-row-state-after powerup (list 0 first-rx)))))))
    (:instance ts-tape-the-fitted-commit-carries-next-length-and-cached-prefix-count
       (rst (car (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins)))
       (rx (cadr (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins)))
       (prior (ts-mp-state-at (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins
          (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
       (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-head-clock-state-after-uses-the-two-pin-bits
       (pins (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins))
       (prior (ts-mp-state-at (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins
          (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
   :expand ((ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)) pins
           (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-nc-live-window-p
      ts-mp-env-at ts-qn-bits-p ts-qn-env ts-tape-the-length-of-an-appended-token
      ts-tape-length-successor-is-defined-within-the-service-capacity
      natp zp posp car-cons cdr-cons (:type-prescription len) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
