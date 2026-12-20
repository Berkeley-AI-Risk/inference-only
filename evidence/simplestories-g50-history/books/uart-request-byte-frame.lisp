(in-package "SV")

(include-book "uart-request-prefix-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-request-accepts-byte-clock (byte k envs outs)
  (let ((phase (fq468-uart-request-prefix-pin 'phase-seen k outs)))
    (and (fq468-uart-request-prefix-live-clock k envs outs)
         (equal (fq468-uart-request-prefix-pin 'valid-seen k outs) 1)
         (equal (fq468-uart-request-prefix-pin 'byte-seen k outs) byte)
         (or (equal phase 0)
             (and (equal phase 2)
                  (equal (fq468-uart-request-prefix-pin 'pending-seen k outs) 0)
                  (equal (fq468-uart-request-prefix-pin 'result-seen k outs) 0))))))

(defund fq468-uart-request-prefix-consume (byte prefix)
  (fq468-uart-request-prefix-step 0 0 0 1 byte (nth 0 prefix) (nth 1 prefix)
                                 (nth 2 prefix) (nth 3 prefix) (nth 4 prefix)))

(defun fq468-uart-request-model-prefix (bytes prefix)
  (if (endp bytes)
      prefix
    (fq468-uart-request-model-prefix (cdr bytes) (fq468-uart-request-prefix-consume (car bytes) prefix))))

(defun fq468-uart-request-byte-prefix-clocks (bytes gaps k envs outs)
  (if (endp bytes)
      t
    (let* ((gap (car gaps))
           (receive (+ k (* 2 gap))))
      (and (natp gap)
           (fq468-uart-request-gap-clocks gap k envs outs)
           (fq468-uart-request-accepts-byte-clock (car bytes) receive envs outs)
           (fq468-uart-request-byte-prefix-clocks (cdr bytes) (cdr gaps) (+ 2 receive) envs outs)))))

(defun fq468-uart-request-byte-prefix-end (bytes gaps k)
  (if (endp bytes)
      k
    (fq468-uart-request-byte-prefix-end (cdr bytes) (cdr gaps) (+ 2 k (* 2 (car gaps))))))

(local
 (defthm fq468-one-receiver-byte-after-a-gap-advances-the-observed-request-prefix
   (let* ((outs (fq468-outputs envs initst))
          (receive (+ k (* 2 gap))))
     (implies (and (natp k) (natp gap)
                   (fq468-uart-request-gap-clocks gap k envs outs)
                   (fq468-uart-request-accepts-byte-clock byte receive envs outs))
              (equal (fq468-uart-request-prefix-at (+ 2 receive) outs)
                     (fq468-uart-request-prefix-consume byte (fq468-uart-request-prefix-at k outs)))))
   :hints (("Goal"
            :use ((:instance fq468-g50-the-uart-request-prefix-survives-arbitrary-qualified-gaps-between-bytes (n gap))
                  (:instance fq468-g50-native-uart-request-prefix-follows-the-receiver-byte-on-the-actual-clock
                    (k (+ k (* 2 gap)))))
            :in-theory (e/d (fq468-uart-request-accepts-byte-clock fq468-uart-request-prefix-consume
                             fq468-uart-request-prefix-at fq468-uart-request-prefix-step)
                            ((tau-system) fq468-outputs fq468-uart-request-gap-clocks
                             fq468-uart-request-prefix-live-clock fq468-uart-request-prefix-pin fq468-uart-crc-byte))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-accepted-receiver-bytes-accumulate-the-reference-request-prefix
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (fq468-uart-request-byte-prefix-clocks bytes gaps k envs outs))
             (equal (fq468-uart-request-prefix-at (fq468-uart-request-byte-prefix-end bytes gaps k) outs)
                    (fq468-uart-request-model-prefix bytes (fq468-uart-request-prefix-at k outs)))))
  :hints (("Goal"
           :induct (fq468-uart-request-byte-prefix-clocks bytes gaps k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-uart-request-accepts-byte-clock
                               fq468-uart-request-gap-clocks fq468-uart-request-prefix-at fq468-uart-request-prefix-consume)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-one-receiver-byte-after-a-gap-advances-the-observed-request-prefix
                   (gap (car gaps)) (byte (car bytes))))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-uart-request-crc (opcode low high)
  (fq468-uart-crc-byte (fq468-uart-crc-byte (fq468-uart-crc-byte (fq468-uart-crc-byte 0 165) opcode) low) high))

(local
 (defthm fq468-four-request-bytes-compute-the-reference-prefix-from-index-zero
   (implies (equal (car prefix) 0)
            (equal (fq468-uart-request-model-prefix (list 165 opcode low high) prefix)
                   (list 4 (fq468-uart-request-crc opcode low high) opcode low high)))
   :hints (("Goal"
            :in-theory (e/d (fq468-uart-request-model-prefix fq468-uart-request-prefix-consume
                             fq468-uart-request-prefix-step fq468-uart-request-crc nth)
                            ((tau-system) fq468-uart-crc-byte))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-the-four-request-bytes-install-the-opcode-payload-and-reference-crc
  (let* ((outs (fq468-outputs envs initst))
         (bytes (list 165 opcode low high))
         (end (fq468-uart-request-byte-prefix-end bytes gaps k)))
    (implies (and (natp k) (equal (car (fq468-uart-request-prefix-at k outs)) 0)
                  (fq468-uart-request-byte-prefix-clocks bytes gaps k envs outs))
             (equal (fq468-uart-request-prefix-at end outs)
                    (list 4 (fq468-uart-request-crc opcode low high) opcode low high))))
  :hints (("Goal"
           :use ((:instance fq468-g50-accepted-receiver-bytes-accumulate-the-reference-request-prefix
                   (bytes (list 165 opcode low high)))
                 (:instance fq468-four-request-bytes-compute-the-reference-prefix-from-index-zero
                   (prefix (fq468-uart-request-prefix-at k (fq468-outputs envs initst)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
