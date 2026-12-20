(in-package "SV")

(include-book "rotary-scratch-operands-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-memory-sampled" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-rotary-native-operand-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-rotary-scratch-operands-fsm-output-map) key k outs))

(defund fq468-rotary-native-selected-exponent (stage k outs)
  (fq468-rotary-native-operand-pin (if (equal stage 1) 'qe-seen 'ke-seen) k outs))

(defund fq468-rotary-native-selected-read-word (stage k outs)
  (fq468-rotary-native-operand-pin (if (equal stage 1) 'qw-seen 'kw-seen) k outs))

(defund fq468-rotary-native-controller-clock (stage k envs outs)
  (let ((rise (+ 1 k)))
    (and (fq468-clock (fq468-rotary-scratch-operands-fsm-constraints) k envs outs)
         (equal (fq468-rotary-native-operand-pin 'phase-seen k outs) 3)
         (equal (fq468-rotary-native-operand-pin 'stage-seen k outs) (+ 3 stage))
         (equal (fq468-rotary-native-operand-pin 'reset-seen k outs) 1)
         (equal (fq468-rotary-native-operand-pin 'rr-seen rise outs) 1)
         (equal (fq468-rotary-native-operand-pin 'ra-seen (+ 2 k) outs) 1)
         (equal (fq468-rotary-native-operand-pin 'clear-seen k outs) 0)
         (equal (fq468-rotary-native-operand-pin 'rc-seen rise outs) 0)
         (equal (fq468-rotary-native-operand-pin 'fault-seen k outs) 0)
         (equal (fq468-rotary-native-operand-pin 'started-seen k outs) 1)
         (equal (fq468-rotary-native-operand-pin 'result-seen k outs) 0)
         (equal (fq468-rotary-native-operand-pin 'rise-result-seen rise outs) 0)
         (unsigned-byte-p 16 (fq468-rotary-native-operand-pin 'op0-seen k outs))
         (unsigned-byte-p 16 (fq468-rotary-native-operand-pin 'op1-seen k outs))
         (unsigned-byte-p 8 (fq468-rotary-native-operand-pin 'qe-seen k outs))
         (unsigned-byte-p 8 (fq468-rotary-native-operand-pin 'ke-seen k outs)))))

(defund fq468-rotary-native-ready-sample (k outs)
  (let ((ready (fq468-rotary-native-operand-pin 'ready-seen k outs)))
    (and (unsigned-byte-p 1 ready)
         (equal (fq468-rotary-native-operand-pin 'rready-seen (+ 1 k) outs) ready))))

(defund fq468-rotary-native-read-sample (stage k outs)
  (let ((word (fq468-rotary-native-selected-read-word stage k outs)))
    (and (unsigned-byte-p 16 word)
         (equal (fq468-rotary-native-operand-pin (if (equal stage 1) 'rqw-seen 'rkw-seen) (+ 1 k) outs) word))))

(local (defthm fq468-rotary-native-after-observers-match-the-next-low-sample
  (let ((map (fq468-rotary-scratch-operands-fsm-output-map)))
    (and (equal (cadr (hons-get 'next-rp map)) (cadr (hons-get 'rp-seen map)))
         (equal (cadr (hons-get 'next-op0 map)) (cadr (hons-get 'op0-seen map)))
         (equal (cadr (hons-get 'next-op1 map)) (cadr (hons-get 'op1-seen map)))
         (equal (cadr (hons-get 'next-q-exp map)) (cadr (hons-get 'qe-seen map)))
         (equal (cadr (hons-get 'next-k-exp map)) (cadr (hons-get 'ke-seen map)))))
  :hints (("Goal" :in-theory (enable fq468-rotary-scratch-operands-fsm-output-map)))
  :rule-classes nil))

(local (in-theory (disable fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence) unsigned-byte-p)))

(defthm fq468-g50-rotary-native-request-clock-preserves-the-pair
  (let* ((outs (fq468-outputs envs initst))
         (rp (fq468-rotary-native-operand-pin 'rp-seen k outs))
         (ready (fq468-rotary-native-operand-pin 'ready-seen k outs))
         (after (+ 2 k)))
    (implies (and (member-equal stage '(1 2)) (member-equal rp '(9 11 5))
                  (fq468-rotary-native-controller-clock stage k envs outs)
                  (fq468-rotary-native-ready-sample k outs))
             (and (equal (fq468-rotary-native-operand-pin 'rp-seen after outs)
                         (if (equal rp 5) (if (equal ready 1) 6 5) (+ 1 rp)))
                  (equal (fq468-rotary-native-operand-pin 'op0-seen after outs)
                         (fq468-rotary-native-operand-pin 'op0-seen k outs))
                  (equal (fq468-rotary-native-operand-pin 'op1-seen after outs)
                         (fq468-rotary-native-operand-pin 'op1-seen k outs))
                  (equal (fq468-rotary-native-selected-exponent stage after outs)
                         (fq468-rotary-native-selected-exponent stage k outs)))))
  :hints (("Goal"
           :use (fq468-rotary-native-after-observers-match-the-next-low-sample
                 (:instance fq468-g50-rotary-request-clocks-preserve-registered-operands
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (enable fq468-rotary-native-controller-clock fq468-rotary-native-ready-sample
                              fq468-rotary-native-selected-exponent fq468-rotary-native-operand-pin
                              fq468-frame-buffer-pin fq468-clock fq468-outputs
                              fq468-rotary-scratch-operands-fsm-output-map)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-rotary-native-capture-clock-latches-the-selected-read-word
  (let* ((outs (fq468-outputs envs initst))
         (rp (fq468-rotary-native-operand-pin 'rp-seen k outs))
         (word (fq468-rotary-native-selected-read-word stage k outs))
         (after (+ 2 k)))
    (implies (and (member-equal stage '(1 2)) (member-equal rp '(10 12))
                  (fq468-rotary-native-controller-clock stage k envs outs)
                  (fq468-rotary-native-read-sample stage k outs))
             (and (equal (fq468-rotary-native-operand-pin 'rp-seen after outs) (if (equal rp 10) 11 5))
                  (equal (fq468-rotary-native-operand-pin 'op0-seen after outs)
                         (if (equal rp 10) word (fq468-rotary-native-operand-pin 'op0-seen k outs)))
                  (equal (fq468-rotary-native-operand-pin 'op1-seen after outs)
                         (if (equal rp 12) word (fq468-rotary-native-operand-pin 'op1-seen k outs)))
                  (equal (fq468-rotary-native-selected-exponent stage after outs)
                         (fq468-rotary-native-selected-exponent stage k outs)))))
  :hints (("Goal"
           :use (fq468-rotary-native-after-observers-match-the-next-low-sample
                 (:instance fq468-g50-rotary-captures-the-query-scratch-operand
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-rotary-captures-the-key-scratch-operand
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (enable fq468-rotary-native-controller-clock fq468-rotary-native-read-sample
                              fq468-rotary-native-selected-exponent fq468-rotary-native-selected-read-word
                              fq468-rotary-native-operand-pin fq468-frame-buffer-pin fq468-clock fq468-outputs
                              fq468-rotary-scratch-operands-fsm-output-map)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-rotary-native-pair-clocks (stage k envs outs)
  (and (fq468-rotary-native-controller-clock stage k envs outs)
       (fq468-rotary-native-controller-clock stage (+ 2 k) envs outs)
       (fq468-rotary-native-controller-clock stage (+ 4 k) envs outs)
       (fq468-rotary-native-controller-clock stage (+ 6 k) envs outs)
       (fq468-rotary-native-ready-sample k outs)
       (fq468-rotary-native-ready-sample (+ 4 k) outs)
       (fq468-rotary-native-read-sample stage (+ 2 k) outs)
       (fq468-rotary-native-read-sample stage (+ 6 k) outs)))

(defthm fq468-g50-rotary-native-four-clocks-install-the-read-pair
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (member-equal stage '(1 2))
                  (equal (fq468-rotary-native-operand-pin 'rp-seen k outs) 9)
                  (fq468-rotary-native-pair-clocks stage k envs outs))
             (and (equal (fq468-rotary-native-operand-pin 'rp-seen (+ 4 k) outs) 11)
                  (equal (fq468-rotary-native-operand-pin 'rp-seen (+ 8 k) outs) 5)
                  (equal (fq468-rotary-native-operand-pin 'op0-seen (+ 8 k) outs)
                         (fq468-rotary-native-selected-read-word stage (+ 2 k) outs))
                  (equal (fq468-rotary-native-operand-pin 'op1-seen (+ 8 k) outs)
                         (fq468-rotary-native-selected-read-word stage (+ 6 k) outs))
                  (equal (fq468-rotary-native-selected-exponent stage (+ 8 k) outs)
                         (fq468-rotary-native-selected-exponent stage k outs)))))
  :hints (("Goal"
           :use (fq468-g50-rotary-native-request-clock-preserves-the-pair
                 (:instance fq468-g50-rotary-native-capture-clock-latches-the-selected-read-word (k (+ 2 k)))
                 (:instance fq468-g50-rotary-native-request-clock-preserves-the-pair (k (+ 4 k)))
                 (:instance fq468-g50-rotary-native-capture-clock-latches-the-selected-read-word (k (+ 6 k))))
           :in-theory (e/d (fq468-rotary-native-pair-clocks)
                           (fq468-outputs fq468-rotary-native-operand-pin fq468-rotary-native-controller-clock
                            fq468-rotary-native-ready-sample fq468-rotary-native-read-sample
                            fq468-rotary-native-selected-exponent fq468-rotary-native-selected-read-word))
           :do-not-induct t))
  :rule-classes nil)
