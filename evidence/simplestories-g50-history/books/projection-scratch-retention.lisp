(in-package "SV")

(include-book "projection-scratch-normalizer-store" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-qkv-scratch-cell-hold-clock (stage slot k envs outs)
  (let* ((map (fq468-projection-qkv-scratch-map stage))
         (address-width (if (equal stage 1) 8 7))
         (width (if (equal stage 1) 4096 2048))
         (memory (fq468-frame-buffer-pin map 'memory-seen k outs)))
    (and (fq468-projection-scratch-sampled-write
          map (fq468-projection-qkv-scratch-constraints stage) address-width k envs outs)
         (or (equal (fq468-frame-buffer-pin map 'write-seen k outs) 0)
             (not (equal (fq468-frame-buffer-pin map 'write-row-seen k outs) slot)))
         (unsigned-byte-p width (4vec->upper memory))
         (unsigned-byte-p width (4vec->lower memory)))))

(local (defthm fq468-g50-projection-qkv-scratch-hold-clock-keeps-the-watched-cell
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-qkv-scratch-map stage))
         (rows (if (equal stage 1) 256 128))
         (before (fq468-projection-scratch-indexed-cell map rows slot k outs)))
    (implies (and (natp k) (natp slot) (member-equal stage '(1 2 3)) (< slot rows)
                  (integerp before) (fq468-projection-qkv-scratch-cell-hold-clock stage slot k envs outs))
             (equal (fq468-projection-scratch-indexed-cell map rows slot (+ 2 k) outs) before)))
  :hints (("Goal"
           :use (fq468-projection-query-scratch-sampled-cell-update
                 fq468-projection-key-scratch-sampled-cell-update
                 fq468-projection-value-scratch-sampled-cell-update)
           :in-theory (e/d (fq468-projection-qkv-scratch-cell-hold-clock fq468-projection-qkv-scratch-map
                            fq468-projection-qkv-scratch-constraints unsigned-byte-p)
                           (fq468-outputs fq468-projection-scratch-sampled-write fq468-projection-scratch-indexed-cell
                            fq468-frame-buffer-pin 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-projection-qkv-scratch-cell-hold-window (n stage slot k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-qkv-scratch-cell-hold-clock stage slot k envs outs)
         (fq468-projection-qkv-scratch-cell-hold-window (1- n) stage slot (+ 2 k) envs outs))))

(defthm fq468-g50-projection-qkv-scratch-cell-survives-qualified-hold-window
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-qkv-scratch-map stage))
         (rows (if (equal stage 1) 256 128))
         (before (fq468-projection-scratch-indexed-cell map rows slot k outs)))
    (implies (and (natp k) (natp n) (natp slot) (member-equal stage '(1 2 3)) (< slot rows)
                  (integerp before) (fq468-projection-qkv-scratch-cell-hold-window n stage slot k envs outs))
             (equal (fq468-projection-scratch-indexed-cell map rows slot (+ k (* 2 n)) outs) before)))
  :hints (("Goal"
           :induct (fq468-projection-qkv-scratch-cell-hold-window n stage slot k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-qkv-scratch-cell-hold-clock
                               fq468-projection-scratch-indexed-cell fq468-projection-qkv-scratch-map)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-projection-qkv-scratch-hold-clock-keeps-the-watched-cell
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-qkv-scratch-indexed-read-clock (stage slot k envs outs)
  (let* ((map (fq468-projection-qkv-scratch-map stage))
         (memory (fq468-frame-buffer-pin map 'memory-seen k outs))
         (width (if (equal stage 1) 4096 2048)))
    (and (fq468-projection-scratch-sampled-read
          map (fq468-projection-qkv-scratch-constraints stage) (if (equal stage 1) 8 7) k envs outs)
         (equal (fq468-frame-buffer-pin map 'read-row-seen k outs) slot)
         (unsigned-byte-p width (4vec->upper memory))
         (unsigned-byte-p width (4vec->lower memory)))))

(local (defthm fq468-g50-projection-qkv-scratch-indexed-read-returns-its-cell
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-qkv-scratch-map stage))
         (rows (if (equal stage 1) 256 128))
         (before (fq468-projection-scratch-indexed-cell map rows slot k outs)))
    (implies (and (natp k) (member-equal stage '(1 2 3))
                  (fq468-projection-qkv-scratch-indexed-read-clock stage slot k envs outs)
                  (integerp before))
             (equal (fq468-frame-buffer-pin map 'next-read-word (+ 2 k) outs) before)))
  :hints (("Goal"
           :use (fq468-projection-query-scratch-sampled-cell-read
                 fq468-projection-key-scratch-sampled-cell-read
                 fq468-projection-value-scratch-sampled-cell-read)
           :in-theory (e/d (fq468-projection-qkv-scratch-indexed-read-clock
                            fq468-projection-qkv-scratch-map fq468-projection-qkv-scratch-constraints)
                           (fq468-outputs fq468-projection-scratch-sampled-read fq468-projection-scratch-indexed-cell
                            fq468-frame-buffer-pin unsigned-byte-p 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-qkv-scratch-read-returns-its-held-normalizer-result
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-qkv-scratch-map stage))
         (rows (if (equal stage 1) 256 128))
         (read (+ k 2 (* 2 gap))))
    (implies (and (natp k) (natp gap) (natp slot) (member-equal stage '(1 2 3)) (< slot rows)
                  (unsigned-byte-p 16 mantissa)
                  (fq468-projection-qkv-scratch-write-context stage slot k envs outs)
                  (fq468-projection-scratch-sampled-write
                   map (fq468-projection-qkv-scratch-constraints stage) (if (equal stage 1) 8 7) k envs outs)
                  (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) 1)
                  (equal (fq468-projection-written-result k outs)
                         (list slot mantissa exponent (if (equal (+ 1 slot) rows) 1 0)))
                  (fq468-projection-qkv-scratch-cell-hold-window gap stage slot (+ 2 k) envs outs)
                  (fq468-projection-qkv-scratch-indexed-read-clock stage slot read envs outs))
             (equal (fq468-frame-buffer-pin map 'next-read-word (+ 2 read) outs) mantissa)))
  :hints (("Goal"
           :use (fq468-g50-projection-accepted-normalization-stores-the-scratch-cell
                 (:instance fq468-g50-projection-qkv-scratch-cell-survives-qualified-hold-window (n gap) (k (+ 2 k)))
                 (:instance fq468-g50-projection-qkv-scratch-indexed-read-returns-its-cell (k (+ k 2 (* 2 gap)))))
           :in-theory (disable fq468-outputs fq468-projection-qkv-scratch-map fq468-projection-qkv-scratch-constraints
                               fq468-projection-scratch-sampled-write fq468-projection-scratch-indexed-cell
                               fq468-projection-qkv-scratch-write-context fq468-projection-qkv-scratch-cell-hold-window
                               fq468-projection-qkv-scratch-indexed-read-clock fq468-frame-buffer-pin
                               fq468-projection-write-pin fq468-projection-written-result unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
