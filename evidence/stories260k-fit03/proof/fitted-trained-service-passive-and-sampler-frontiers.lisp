; Carry the launch state through passive tape updates and reached sampler clocks.
(in-package "SV")
(include-book "fitted-trained-service-accepted-prefix-through-draw"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-tailbus-one-pin
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior))
   (and (bitp (car (nth i pins))) (bitp (cadr (nth i pins)))
        (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ i) pins prior)) :in-theory (e/d (ts-qn-bits-p natp) (ts-mp-env-at ts-nc-live-window-p svex-eval nth ts-control-cancel-form))))))

(local (defthmd ts-service-the-full-tape-snapshot-supplies-a-cached-suffix
 (implies (and (natp cached) (ts-lpos-tape-snapshot-p 0 limit prior tape))
   (ts-lpos-tape-snapshot-p cached limit prior tape))
 :hints (("Goal" :use ((:instance ts-lpos-tape-snapshot-p-necc
    (start 0) (pos (ts-lpos-tape-snapshot-p-witness cached limit prior tape))))
   :expand ((ts-lpos-tape-snapshot-p cached limit prior tape))
   :in-theory (union-theories '(natp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-an-accepted-step-from-a-ready-idle-core-establishes-the-request-entry
 (let* ((p (list rst rx))
        (env (ts-row-edge-env rst rx prior))
        (len (len tape)))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
          (bitp rst) (bitp rx) (unsigned-byte-p 7 cached) (< cached len) (posp len) (<= len 128)
          (equal (nth 5 regs) len)
          (ts-runidle-defined-idle-cursor-p env)
          (ts-fp-safe-p prior) (ts-dual-lut-ready-p prior)
          (ts-iter-initial-engines-p (list p) prior)
          (ts-lpos-tape-snapshot-p 0 (1- len) prior tape)
          (ts-kframe-cache-prefix-agrees-p cached 0 prior (ts-lpos-model-prefix cached 0 nil tape) tape))
   (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)))
 :hints (("Goal" :use (
      (:instance ts-tape-the-accepted-launch-preserves-the-initial-tape-and-length (q (nth 0 pins)))
      (:instance ts-runidle-a-typed-idle-clock-carries-all-readiness-into-the-next-edge
        (pins (list (nth 0 pins))))
      (:instance ts-kpass-a-passive-fitted-edge-retains-the-computed-cache-prefix
        (pin (list rst rx)) (ram (ts-lpos-model-prefix cached 0 nil tape)))
      (:instance ts-service-the-full-tape-snapshot-supplies-a-cached-suffix
        (limit (1- (len tape))) (prior (ts-lpos-launched-state rst rx prior))))
   :in-theory (union-theories '(ts-runidle-defined-idle-cursor-p ts-kpass-edge-p
      ts-lpos-request-entry-p ts-lpos-request-limit ts-lpos-launched-state ts-launch-observe ts-head-clock-field
      ts-qn-env ts-qn-bits-p posp natp unsigned-byte-p integer-range-p acl2::loghead-identity
      car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e nfix) (:e equal) (:e expt) (:e <))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-service-token-from-append-registers (regs)
  (logapp 8 (nth 2 regs) (loghead 1 (nth 3 regs))))

(defthmd ts-service-the-append-payload-is-the-command-token
 (implies (ts-parser-registers-defined-p nil env)
  (let* ((regs (ts-packet-model-state nil env))
         (token (ts-service-token-from-append-registers regs)))
   (and (unsigned-byte-p 9 token)
        (equal (svex-eval (ts-tape-decoded-append-payload) env) token))))
 :hints (("Goal" :use (
      (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "low_byte")))
      (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "high_byte")))
      (:instance ts-rng-concat-on-integers
        (width 8) (a (ts-settings-port 8 "low_byte"))
        (b (s14-public-limit-term 1 (ts-settings-port 8 "high_byte"))))
      (:instance ts-rng-width-on-an-integer (width 1) (form (ts-settings-port 8 "high_byte"))))
   :in-theory (union-theories '(ts-service-token-from-append-registers ts-packet-model-state ts-tape-decoded-append-payload
        ts-parser-registers-defined-p ts-parser-register-forms ts-product-clock-defined-operands-p
        ts-rng-concat-on-integers ts-row-eval-of-integer bitops::unsigned-byte-p-of-logapp
        bitops::unsigned-byte-p-of-loghead acl2::loghead-identity (:type-prescription acl2::loghead-type)
        svexlist-eval nth endp car-cons cdr-cons unsigned-byte-p integer-range-p
        (:e ts-parser-register-fields) (:e member-equal) (:e consp) (:e endp) (:e car) (:e cdr)
        (:e natp) (:e integerp) (:e nfix) (:e equal) (:e expt) (:e zp) (:e binary-+) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-an-idle-append-preserves-the-fitted-tape-and-cache-prefix
 (let* ((p (list rst rx))
        (env (ts-row-edge-env rst rx prior))
        (receiver (s14-fitted-receiver-view prior)) (regs (ts-packet-model-state nil env))
        (reply (ts-link-packet-reply (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode receiver)) regs))
        (after (ts-row-state-after prior p))
        (word (ts-service-token-from-append-registers regs))
        (next-tape (append tape (list word))))
  (implies (and (bitp rst) (bitp rx) (s14-rxp receiver)
                (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env)
                (equal reply '(1 #x80)) (equal (svex-eval (ts-control-core-busy-form) env) 0)
                (unsigned-byte-p 8 (len tape))
                (equal (svex-eval (ts-launch-word 8 "length" nil) env) (len tape))
                (natp cached) (<= cached (len tape))
                (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape)
                (ts-kframe-cache-prefix-agrees-p cached 0 prior (ts-lpos-model-prefix cached 0 nil tape) tape))
   (and (ts-lpos-tape-snapshot-p 0 (len tape) after next-tape)
        (ts-kframe-cache-prefix-agrees-p cached 0 after (ts-lpos-model-prefix cached 0 nil next-tape) next-tape))))
 :hints (("Goal" :use (
      ts-tape-the-independent-decoder-selects-each-fitted-tape-write
      ts-tape-the-independent-decoder-supplies-the-fitted-append-word
      (:instance ts-service-the-append-payload-is-the-command-token (env (ts-row-edge-env rst rx prior)))
      (:instance ts-tape-a-fitted-write-appends-the-observed-word-to-the-snapshot (pin (list rst rx)))
      (:instance ts-kpass-a-passive-append-preserves-the-fresh-reference-cache-prefix
        (pin (list rst rx))
        (word (ts-service-token-from-append-registers (ts-packet-model-state nil (ts-row-edge-env rst rx prior))))))
   :in-theory (union-theories '(ts-kpass-edge-p ts-qn-env ts-qn-bits-p
      car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal) (:e member-equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-passive-no-write-clock-keeps-the-tape-and-model-cache
 (let* ((pin (list rst rx))
        (env (ts-row-edge-env rst rx prior))
        (after (ts-row-state-after prior pin))
        (ram (ts-lpos-model-prefix cached 0 nil tape)))
  (implies (and (bitp rst) (bitp rx) (equal (svex-eval (ts-control-core-busy-form) env) 0)
                (equal (svex-eval (ts-lpos-tape-write-contact) env) 0)
                (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape)
                (ts-kframe-cache-prefix-agrees-p cached 0 prior ram tape))
   (and (ts-lpos-tape-snapshot-p 0 (1- (len tape)) after tape)
        (ts-kframe-cache-prefix-agrees-p cached 0 after ram tape))))
 :hints (("Goal" :use (
     (:instance ts-tape-no-fitted-write-retains-the-snapshot (pin (list rst rx)))
     (:instance ts-kpass-a-passive-fitted-edge-retains-the-computed-cache-prefix
        (pin (list rst rx)) (ram (ts-lpos-model-prefix cached 0 nil tape))))
   :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-kpass-edge-p car-cons cdr-cons (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-an-empty-cache-prefix-does-not-depend-on-fitted-memory
 (ts-kframe-cache-prefix-agrees-p 0 0 prior ram tape)
 :hints (("Goal" :expand ((ts-kframe-cache-prefix-agrees-p 0 0 prior ram tape))
    :in-theory (union-theories '(ts-kframe-computed-address-p ts-latt-point-p
         unsigned-byte-p integer-range-p (:e integerp) (:e equal) (:e <) (:e expt))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-indexed-mass-timeline-advances-on-its-live-edge
  (let ((before (ts-head-arithmetic-slot-env n pins prior))
        (after (ts-head-arithmetic-slot-env (1+ n) pins prior)))
    (implies (and (unsigned-byte-p 11 n) (ts-nc-live-window-p (1+ n) pins prior)
                  (ts-mass-scan-contacts-at n best before))
             (ts-mass-scan-contacts-at (1+ n) best after)))
  :hints (("Goal"
           :use (ts-mass-scan-timeline-arithmetic (:instance ts-tailbus-one-pin (i n))
                 ts-head-logit-slot-state-is-advanced-by-one-sample
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins))
                            (prior (ts-head-arithmetic-slot-state n pins prior)))
                 (:instance ts-mass-scan-controller-steps-and-keeps-the-maximum
                            (phase (ts-mass-scan-phase-at n))
                            (rst (car (nth n pins))) (rx (cadr (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins prior))))
           :in-theory (union-theories '(ts-mass-scan-contacts-at ts-head-arithmetic-slot-env ts-mp-env-at ts-qn-env ts-last-indexed-slot-state-is-the-original-clock-state
                                        ts-control-live-phase-p unsigned-byte-p integer-range-p natp
                                        (:e integerp) (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-service-the-reached-mass-prefix-has-the-original-clock-contacts
  (implies (and (natp n) (<= n 2048)
                (ts-nc-live-window-p n pins prior)
                (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)))
           (ts-mass-scan-contacts-at n best (ts-head-arithmetic-slot-env n pins prior)))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) natp zp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-service-the-indexed-mass-timeline-advances-on-its-live-edge (n (1- n)))
                 (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (1- n))))
           :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p fix-of-number
                                        unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))


(defthmd ts-service-the-indexed-cdf-timeline-advances-on-its-live-edge
  (let ((before (ts-head-arithmetic-slot-env n pins prior))
        (after (ts-head-arithmetic-slot-env (1+ n) pins prior)))
    (implies (and (unsigned-byte-p 10 n) (ts-nc-live-window-p (1+ n) pins prior)
                  (ts-cdf-clock-contacts-at n target before))
             (ts-cdf-clock-contacts-at (1+ n) target after)))
  :hints (("Goal"
           :use (ts-cdf-clock-timeline-arithmetic (:instance ts-tailbus-one-pin (i n))
                 ts-head-logit-slot-state-is-advanced-by-one-sample
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins))
                            (prior (ts-head-arithmetic-slot-state n pins prior)))
                 (:instance ts-cdf-clock-steps-and-keeps-the-target
                            (phase (ts-cdf-clock-phase-at n))
                            (rst (car (nth n pins))) (rx (cadr (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins prior))))
           :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-head-arithmetic-slot-env ts-mp-env-at ts-qn-env ts-last-indexed-slot-state-is-the-original-clock-state
                                        ts-control-live-phase-p unsigned-byte-p integer-range-p natp
                                        (:e integerp) (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-service-the-reached-cdf-prefix-has-the-original-clock-contacts
  (implies (and (natp n) (<= n 1024)
                (ts-nc-live-window-p n pins prior)
                (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)))
           (ts-cdf-clock-contacts-at n target (ts-head-arithmetic-slot-env n pins prior)))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) natp zp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-service-the-indexed-cdf-timeline-advances-on-its-live-edge (n (1- n)))
                 (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (1- n))))
           :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p fix-of-number
                                        unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))



(defthmd ts-service-an-elapsed-mass-prefix-types-the-next-edge-even-if-it-cancels
 (let* ((env (ts-head-arithmetic-slot-env n pins prior))
        (start (ts-head-arithmetic-slot-env 0 pins prior)))
  (implies (and (natp n) (<= n 2048)
                (ts-nc-live-window-p n pins prior)
                (ts-mass-scan-contacts-at 0 best start))
     (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                      (svex-eval (ts-control-phase-form) env)))
          (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                             (svex-eval (ts-settings-commit-row-field) env)))
          (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (
       ts-service-the-reached-mass-prefix-has-the-original-clock-contacts
       ts-mass-scan-timeline-arithmetic
       (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
         (env (ts-head-arithmetic-slot-env n pins prior))))
   :in-theory (union-theories '(ts-mass-scan-contacts-at ts-mass-scan-phase-at ts-service-core-idle-p ts-service-core-completion-p
       natp member-equal unsigned-byte-p integer-range-p (:e expt) (:e unsigned-byte-p) (:e integerp) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-an-elapsed-cdf-prefix-types-the-next-edge-with-its-commit-or-cancel
 (let ((env (ts-head-arithmetic-slot-env n pins prior)) (start (ts-head-arithmetic-slot-env 0 pins prior)))
  (implies (and (natp n) (<= n 1024)
                (ts-nc-live-window-p n pins prior)
                (ts-cdf-clock-contacts-at 0 target start)
                (bitp (svex-eval (ts-control-cancel-form) env))
                (implies (and (equal n 1023) (equal (svex-eval (ts-control-cancel-form) env) 0))
                  (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) env))))
     (ts-link-core-inputs-p env)))
 :hints (("Goal" :use (
      ts-service-the-reached-cdf-prefix-has-the-original-clock-contacts
      ts-cdf-clock-timeline-arithmetic
      (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
         (env (ts-head-arithmetic-slot-env n pins prior)))
      (:instance ts-service-the-cancelled-crossing-edge-has-defined-serial-controls
         (env (ts-head-arithmetic-slot-env n pins prior)))
      (:instance ts-wire-a-typed-live-crossing-with-a-defined-selected-token-supplies-serial-controls
         (env (ts-head-arithmetic-slot-env n pins prior)))
      (:instance ts-cdf-commit-is-one-exactly-on-row-511
         (env (ts-head-arithmetic-slot-env n pins prior)))
      ts-tape-cdf-address-is-the-last-crossing-only-at-1023)
   :cases ((equal n 1024))
   :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-control-live-phase-p acl2::loghead-identity (:e ts-cdf-clock-phase-at)
       bitp natp member-equal unsigned-byte-p integer-range-p
       (:e expt) (:e unsigned-byte-p) (:e loghead) (:e integerp) (:e binary-+) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-service-two-live-draw-clocks-initialize-any-nonempty-live-product-prefix
  (let* ((first (ts-row-edge-env rst rx prior))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx))))
         (product (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior))
         (edge (ts-row-edge-env (caar product-pins) (cadar product-pins) product))
         (total (svex-eval (ts-mass-scan-total-form) first))
         (lo (svex-eval (ts-draw-state-low) first)) (hi (svex-eval (ts-draw-state-high) first)))
    (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (ts-control-live-phase-p 5 t first) (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi) (unsigned-byte-p 40 total)
                  (not (equal (len product-pins) 0)) (ts-head-clock-uncanceled-window-p product-pins product 0))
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
           :in-theory (union-theories '(ts-cdf-draw-history-reaches-the-product ts-product-clock-ready-p endp
                                        ts-product-clock-draw-word ts-control-live-phase-p unsigned-byte-p integer-range-p
                                        (:e expt) (:e <) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-full-qualified-product-initializes-the-cumulative-scan
 (let* ((first (ts-row-edge-env (caar history) (cadar history) prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-replay history prior))))
  (implies (and (equal (len history) 64)
                (ts-product-clock-ready-p 0 total word 0 first)
                (ts-head-clock-uncanceled-window-p history prior 0))
    (and (ts-cdf-clock-contacts-at 0 (acl2::ts-product-clock-loop 64 word total 0) after)
         (ts-link-core-inputs-p after))))
 :hints (("Goal" :use (
     (:instance ts-product-clock-product-window-computes-the-reference-loop (k 0) (work 0) (pos 0))
     (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
        (env (ts-row-edge-env next-rst next-rx (ts-row-replay history prior)))))
   :in-theory (union-theories '(ts-cdf-clock-contacts-at acl2::unicity-of-0 fix-of-number
       unsigned-byte-p integer-range-p (:e ts-cdf-clock-phase-at) (:e ts-cdf-clock-row-at)
       (:e expt) (:e integerp) (:e <) (:e equal) (:e binary-+))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

