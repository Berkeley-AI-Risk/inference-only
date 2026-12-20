(in-package "SV")

(include-book "kv-stage-native-memory-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-kv-stage-native-memory-window (n k coordinate envs outs)
  (if (zp n)
      t
    (and (fq468-kv-stage-native-memory-sample coordinate k envs outs)
         (fq468-kv-stage-native-memory-window (1- n) (+ 2 k) coordinate envs outs))))

(local (defund fq468-kv-stage-native-next-known-cell (writer coordinate k outs known)
  (let ((pair (fq468-kv-stage-pair writer k outs)))
    (if (and (fq468-kv-stage-takes-pair writer k outs) (equal (first pair) coordinate))
        (fq468-kv-stage-packed-pair (second pair) (third pair))
      known))))

(local (defun fq468-kv-stage-native-memory-induct (n k writer coordinate outs known)
  (if (zp n)
      known
    (fq468-kv-stage-native-memory-induct
     (1- n) (+ 2 k) writer coordinate outs
     (fq468-kv-stage-native-next-known-cell writer coordinate k outs known)))))

(local (defthm fq468-kv-stage-native-memory-fold-consumes-one-clock
  (implies (posp n)
           (equal (fq468-kv-stage-memory-fold
                   (fq468-kv-stage-accepted-pairs n k writer outs) coordinate known)
                  (fq468-kv-stage-memory-fold
                   (fq468-kv-stage-accepted-pairs (1- n) (+ 2 k) writer outs) coordinate
                   (fq468-kv-stage-native-next-known-cell writer coordinate k outs known))))
  :hints (("Goal"
           :expand ((fq468-kv-stage-accepted-pairs n k writer outs))
           :in-theory (e/d (fq468-kv-stage-native-next-known-cell)
                           (fq468-kv-stage-accepted-pairs fq468-kv-stage-takes-pair
                            fq468-kv-stage-pair fq468-kv-stage-packed-pair
                            fq468-kv-stage-native-writer-view))
           :do-not-induct t))))

(local (defthm fq468-kv-stage-native-memory-fold-keeps-the-seed-without-clocks
  (implies (zp n)
           (equal (fq468-kv-stage-memory-fold
                   (fq468-kv-stage-accepted-pairs n k writer outs) coordinate known)
                  known))
  :hints (("Goal" :expand ((fq468-kv-stage-accepted-pairs n k writer outs))))))

; An uninitialized cell may remain four-state until the first write.
(defthm fq468-g50-kv-stage-first-write-establishes-the-physical-cell-history
  (let* ((outs (fq468-outputs envs initst))
         (writer (fq468-kv-stage-native-writer-view))
         (final (fq468-kv-stage-memory-fold
                 (fq468-kv-stage-accepted-pairs n k writer outs) coordinate known)))
    (implies (and (natp n) (natp k) (unsigned-byte-p 7 coordinate)
                  (fq468-kv-stage-native-memory-window n k coordinate envs outs)
                  (implies (integerp known)
                           (equal (fq468-kv-stage-native-coordinate-cell coordinate k outs) known))
                  (integerp final))
             (equal (fq468-kv-stage-native-coordinate-cell coordinate (+ k (* 2 n)) outs) final)))
  :hints (("Goal"
           :induct (fq468-kv-stage-native-memory-induct
                    n k (fq468-kv-stage-native-writer-view) coordinate (fq468-outputs envs initst) known)
           :in-theory (disable fq468-outputs fq468-kv-stage-native-writer-view
                               fq468-kv-stage-native-memory-sample fq468-kv-stage-native-coordinate-cell
                               fq468-kv-stage-native-next-known-cell fq468-kv-stage-takes-pair
                               fq468-kv-stage-pair fq468-kv-stage-packed-pair
                               fq468-kv-stage-accepted-pairs fq468-kv-stage-memory-fold)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-kv-stage-acceptance-updates-its-physical-coordinate-cell
           :in-theory (enable fq468-kv-stage-native-next-known-cell)))
  :rule-classes nil)

(defthm fq468-g50-kv-stage-quiet-window-preserves-a-known-physical-cell
  (let* ((outs (fq468-outputs envs initst))
         (writer (fq468-kv-stage-native-writer-view))
         (initial (fq468-kv-stage-native-coordinate-cell coordinate k outs)))
    (implies (and (natp n) (natp k) (unsigned-byte-p 7 coordinate)
                  (fq468-kv-stage-native-memory-window n k coordinate envs outs)
                  (equal (fq468-kv-stage-accepted-pairs n k writer outs) nil)
                  (integerp initial))
             (equal (fq468-kv-stage-native-coordinate-cell coordinate (+ k (* 2 n)) outs)
                    initial)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-stage-first-write-establishes-the-physical-cell-history
                   (known (fq468-kv-stage-native-coordinate-cell coordinate k (fq468-outputs envs initst)))))
           :expand ((:free (cell) (fq468-kv-stage-memory-fold nil coordinate cell)))
           :in-theory (disable fq468-outputs fq468-kv-stage-native-writer-view
                               fq468-kv-stage-native-memory-window fq468-kv-stage-native-coordinate-cell
                               fq468-kv-stage-accepted-pairs fq468-kv-stage-memory-fold)
           :do-not-induct t))
  :rule-classes nil)
