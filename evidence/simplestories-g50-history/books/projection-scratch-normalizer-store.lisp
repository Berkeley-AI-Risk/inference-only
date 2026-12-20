(in-package "SV")

(include-book "projection-scratch-write-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-memory-sampled" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-qkv-write-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-qkv-scratch-map (stage)
  (case stage
    (1 (fq468-projection-query-scratch-fsm-output-map))
    (2 (fq468-projection-key-scratch-fsm-output-map))
    (3 (fq468-projection-value-scratch-fsm-output-map))))

(defund fq468-projection-qkv-scratch-constraints (stage)
  (case stage
    (1 (fq468-projection-query-scratch-fsm-constraints))
    (2 (fq468-projection-key-scratch-fsm-constraints))
    (3 (fq468-projection-value-scratch-fsm-constraints))))

(local (defthm fq468-projection-qkv-memory-probes-are-the-routed-write-ports
  (let ((map (fq468-projection-qkv-scratch-map stage)))
    (implies (member-equal stage '(1 2 3))
             (equal (list (fq468-frame-buffer-pin map 'write-seen k outs)
                          (fq468-frame-buffer-pin map 'write-row-seen k outs)
                          (fq468-frame-buffer-pin map 'write-word-seen k outs))
                    (case stage
                      (1 (list (fq468-projection-scratch-port-pin 'q-write k outs)
                               (fq468-projection-scratch-port-pin 'q-write-row k outs)
                               (fq468-projection-scratch-port-pin 'q-write-word k outs)))
                      (2 (list (fq468-projection-scratch-port-pin 'k-write k outs)
                               (fq468-projection-scratch-port-pin 'k-write-row k outs)
                               (fq468-projection-scratch-port-pin 'k-write-word k outs)))
                      (otherwise (list (fq468-projection-scratch-port-pin 'v-write k outs)
                                       (fq468-projection-scratch-port-pin 'v-write-row k outs)
                                       (fq468-projection-scratch-port-pin 'v-write-word k outs)))))))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-qkv-scratch-map fq468-projection-scratch-port-pin
                            fq468-frame-buffer-pin fq468-qkv-scratch-ports-fsm-output-map
                            fq468-projection-query-scratch-fsm-output-map fq468-projection-key-scratch-fsm-output-map
                            fq468-projection-value-scratch-fsm-output-map)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil))

(local (defthm fq468-g50-projection-qkv-selected-write-stores-its-physical-port-word
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-qkv-scratch-map stage))
         (constraints (fq468-projection-qkv-scratch-constraints stage))
         (rows (if (equal stage 1) 256 128)))
    (implies (and (natp k) (member-equal stage '(1 2 3)) (natp slot) (< slot rows)
                  (fq468-projection-scratch-sampled-write map constraints (if (equal stage 1) 8 7) k envs outs)
                  (equal (fq468-frame-buffer-pin map 'write-seen k outs) 1)
                  (equal (fq468-frame-buffer-pin map 'write-row-seen k outs) slot))
             (equal (fq468-projection-scratch-indexed-cell map rows slot (+ 2 k) outs)
                    (fq468-frame-buffer-pin map 'write-word-seen k outs))))
  :hints (("Goal"
           :use (fq468-projection-query-scratch-sampled-cell-update
                 fq468-projection-key-scratch-sampled-cell-update
                 fq468-projection-value-scratch-sampled-cell-update)
           :in-theory (e/d (fq468-projection-qkv-scratch-map fq468-projection-qkv-scratch-constraints unsigned-byte-p)
                           (fq468-outputs fq468-projection-scratch-sampled-write fq468-projection-scratch-indexed-cell
                            fq468-frame-buffer-pin))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-accepted-normalization-stores-the-scratch-cell
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-qkv-scratch-map stage))
         (constraints (fq468-projection-qkv-scratch-constraints stage))
         (rows (if (equal stage 1) 256 128)))
    (implies (and (natp k) (member-equal stage '(1 2 3)) (natp slot) (< slot rows)
                  (unsigned-byte-p 16 mantissa)
                  (fq468-projection-qkv-scratch-write-context stage slot k envs outs)
                  (fq468-projection-scratch-sampled-write map constraints (if (equal stage 1) 8 7) k envs outs)
                  (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) 1)
                  (equal (fq468-projection-written-result k outs)
                         (list slot mantissa exponent (if (equal (+ 1 slot) rows) 1 0))))
             (equal (fq468-projection-scratch-indexed-cell map rows slot (+ 2 k) outs) mantissa)))
  :hints (("Goal"
           :use (fq468-g50-accepted-normalizer-result-drives-its-indexed-qkv-scratch-write
                 fq468-g50-projection-qkv-selected-write-stores-its-physical-port-word
                 (:instance fq468-projection-qkv-memory-probes-are-the-routed-write-ports
                   (outs (fq468-outputs envs initst))))
           :in-theory (disable fq468-outputs fq468-frame-buffer-pin fq468-projection-qkv-scratch-map
                               fq468-projection-qkv-scratch-constraints fq468-projection-qkv-scratch-write-context
                               fq468-projection-scratch-sampled-write fq468-projection-scratch-indexed-cell
                               fq468-projection-write-pin fq468-projection-written-result fq468-projection-scratch-port-pin
                               unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-qkv-sampled-accepts (stalls stage slot k envs outs)
  (if (endp stalls)
      t
    (let ((accept (+ k 12 (* 2 (car stalls)))))
      (and (natp (car stalls))
           (fq468-projection-qkv-scratch-write-context stage slot accept envs outs)
           (fq468-projection-scratch-sampled-write
            (fq468-projection-qkv-scratch-map stage) (fq468-projection-qkv-scratch-constraints stage)
            (if (equal stage 1) 8 7) accept envs outs)
           (fq468-projection-qkv-sampled-accepts (cdr stalls) stage (+ 1 slot) (+ 2 accept) envs outs)))))

(defun fq468-projection-qkv-stored-normalizer-results (stalls stage slot k mantissas outs)
  (if (endp stalls)
      t
    (let* ((after (+ k 14 (* 2 (car stalls))))
           (rows (if (equal stage 1) 256 128)))
      (and (equal (fq468-projection-scratch-indexed-cell (fq468-projection-qkv-scratch-map stage) rows slot after outs)
                  (loghead 16 (nth slot mantissas)))
           (fq468-projection-qkv-stored-normalizer-results (cdr stalls) stage (+ 1 slot) after mantissas outs)))))

(defthm fq468-g50-projection-ordered-normalizer-transfers-store-the-qkv-scratch-rows
  (let ((outs (fq468-outputs envs initst))
        (rows (if (equal stage 1) 256 128)))
    (implies (and (natp k) (member-equal stage '(1 2 3)) (natp slot) (<= (+ slot (len stalls)) rows)
                  (fq468-projection-qkv-sampled-accepts stalls stage slot k envs outs)
                  (fq468-projection-modeled-write-frame-transfers stalls slot k rows exponent mantissas outs))
             (fq468-projection-qkv-stored-normalizer-results stalls stage slot k mantissas outs)))
  :hints (("Goal"
           :induct (fq468-projection-qkv-sampled-accepts stalls stage slot k envs (fq468-outputs envs initst))
           :in-theory (e/d (bitops::unsigned-byte-p-of-loghead)
                           (fq468-outputs fq468-projection-qkv-scratch-map fq468-projection-qkv-scratch-constraints
                            fq468-projection-qkv-scratch-write-context fq468-projection-scratch-sampled-write
                            fq468-projection-scratch-indexed-cell fq468-projection-write-pin fq468-projection-written-result
                            loghead nth unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-projection-accepted-normalization-stores-the-scratch-cell
                    (k (+ k 12 (* 2 (car stalls))))
                    (mantissa (loghead 16 (nth slot mantissas))) (exponent (loghead 8 exponent))))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-scratch-search-end-is-a-natural-clock
  (implies (and (natp rows) (natp k))
           (natp (fq468-projection-find-search-end rows candidate k records)))
  :hints (("Goal"
           :induct (fq468-projection-find-search-end rows candidate k records)
           :in-theory (disable fq468-projection-frame-fits)
           :do-not '(generalize eliminate-destructors)))))

(local (defthm fq468-projection-scratch-write-start-is-a-natural-clock
  (implies (and (natp rows) (natp select-end))
           (natp (fq468-projection-oracle-write-start rows select-end records)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-oracle-write-start)
                           (fq468-projection-find-search-end fq468-projection-model-scalar-rows
                            acl2::ssv-candidate acl2::nrm-clamp strip-cars strip-cdrs))))))

(defthm fq468-g50-projection-fixed-qkv-normalization-stores-its-oracle-scratch-rows
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (rows (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 rows xs input-exp))
         (select (+ k (* 2 n)))
         (select-end (+ select (* 8 rows)))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (guess (acl2::ssv-candidate values exps))
         (normalized (acl2::ssv-normalize-mixed values exps))
         (write (fq468-projection-oracle-write-start rows select-end records)))
    (implies (and (natp k) (posp n) (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (fq468-projection-native-frame-window groups k 0 rows xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) rows envs outs)
                  (fq468-projection-select-clock-window rows select envs outs)
                  (fq468-projection-shifter-idle-p select-end outs)
                  (implies guess (fq468-projection-find-search-clocks
                                   rows (acl2::nrm-clamp guess) select-end records envs outs))
                  (< (acl2::ssv-select-exponent values exps) 32)
                  (equal (len stalls) rows)
                  (fq468-projection-write-frame-clocks stalls write envs outs)
                  (fq468-projection-qkv-sampled-accepts stalls (+ 1 job) 0 write envs outs))
             (and (fq468-projection-qkv-stored-normalizer-results stalls (+ 1 job) 0 write (cdr normalized) outs)
                  (equal (fq468-projection-find-state (fq468-projection-write-frame-end stalls write) outs)
                         (list 10 rows (1- rows) (car normalized) 1 0)))))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-retires-its-complete-oracle-normalization
                 (:instance fq468-g50-projection-ordered-normalizer-transfers-store-the-qkv-scratch-rows
                   (stage (+ 1 job)) (slot 0)
                   (k (fq468-projection-oracle-write-start
                       (if (equal job 0) 256 128)
                       (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                          (* 8 (if (equal job 0) 256 128)))
                       (fq468-projection-frame-model-rows
                        (fq468-qkv-native-frame-groups schedule layer job 0 image)
                        0 (if (equal job 0) 256 128) xs input-exp)))
                   (exponent (car (acl2::ssv-normalize-mixed
                                   (strip-cars (fq468-projection-model-scalar-rows
                                                (if (equal job 0) 256 128) 0 (fq468-projection-frame-model-rows
                                                (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                                0 (if (equal job 0) 256 128) xs input-exp)))
                                   (strip-cdrs (fq468-projection-model-scalar-rows
                                                (if (equal job 0) 256 128) 0 (fq468-projection-frame-model-rows
                                                (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                                0 (if (equal job 0) 256 128) xs input-exp))))))
                   (mantissas (cdr (acl2::ssv-normalize-mixed
                                    (strip-cars (fq468-projection-model-scalar-rows
                                                 (if (equal job 0) 256 128) 0 (fq468-projection-frame-model-rows
                                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                                 0 (if (equal job 0) 256 128) xs input-exp)))
                                    (strip-cdrs (fq468-projection-model-scalar-rows
                                                 (if (equal job 0) 256 128) 0 (fq468-projection-frame-model-rows
                                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                                 0 (if (equal job 0) 256 128) xs input-exp))))))))
           :in-theory (disable fq468-outputs fq468-qkv-native-frame-groups fq468-projection-frame-clocks
                               fq468-projection-frame-model-rows fq468-projection-native-frame-window
                               fq468-projection-ordered-capture-window fq468-projection-final-capture-clock
                               fq468-projection-select-clock-window fq468-projection-find-search-clocks
                               fq468-projection-oracle-write-start fq468-projection-write-frame-clocks
                               fq468-projection-write-frame-end fq468-projection-modeled-write-frame-transfers
                               fq468-projection-find-state fq468-projection-find-scan-registers-defined-p
                               fq468-projection-shifter-idle-p fq468-projection-ram-holds-model-slots
                               fq468-projection-qkv-sampled-accepts fq468-projection-qkv-stored-normalizer-results
                               fq468-projection-model-scalar-rows acl2::ssv-select-exponent acl2::ssv-normalize-mixed
                               acl2::ssv-candidate acl2::nrm-clamp strip-cars strip-cdrs
                               qpw-wordsp fq468-projection-image-metadata-agrees)
           :do-not-induct t))
  :rule-classes nil)
