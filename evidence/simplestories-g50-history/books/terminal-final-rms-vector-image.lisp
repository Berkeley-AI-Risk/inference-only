(in-package "SV")

(include-book "terminal-final-rms-input-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-final-rms-pack-vector-prefix (n frame)
  (if (zp n)
      0
    (logapp 16 (loghead 16 (nth (1- n) frame))
            (fq468-final-rms-pack-vector-prefix (1- n) frame))))

(local
 (defthm fq468-final-rms-vector-fields-are-the-truncated-rails
   (let* ((ram (fq468-final-rms-vector-ram-fsm-output-map))
          (mem (fq468-projection-tile-pin 'memory-seen ram k outs))
          (shift (* 16 (- 255 row)))
          (word (fq468-g50-final-rms-vector-cell row k outs)))
     (implies (and (natp row) (< row 256))
              (and (equal (4vec->upper word) (loghead 16 (logtail shift (4vec->upper mem))))
                   (equal (4vec->lower word) (loghead 16 (logtail shift (4vec->lower mem)))))))
   :hints (("Goal"
            :use ((:instance bitops::logtail-of-ash (bitops::sh1 0) (bitops::sh2 (* 16 (- 255 row)))
                             (bitops::x (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                                       (fq468-final-rms-vector-ram-fsm-output-map) k outs))))
                  (:instance bitops::logtail-of-ash (bitops::sh1 0) (bitops::sh2 (* 16 (- 255 row)))
                             (bitops::x (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                                       (fq468-final-rms-vector-ram-fsm-output-map) k outs)))))
            :in-theory (e/d (fq468-g50-final-rms-vector-cell 4vec-part-select 4vec-rsh 4vec-zero-ext
                             4vec-shift-core 2vec->val 4vec->upper 4vec->lower)
                            (loghead logtail ash fq468-projection-tile-pin
                             (:e fq468-final-rms-vector-ram-fsm-output-map)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-vector-rails-are-4096-bits
   (let ((mem (fq468-projection-tile-pin 'memory-seen (fq468-final-rms-vector-ram-fsm-output-map) k outs)))
     (and (unsigned-byte-p 4096 (4vec->upper mem))
          (unsigned-byte-p 4096 (4vec->lower mem))))
   :hints (("Goal" :in-theory (e/d (fq468-projection-tile-pin lhs-eval-zx 4vec-concat 4vec-zero-ext)
                                  (loghead unsigned-byte-p nth))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-vector-split-one-packed-word
   (let* ((shift (* 16 (- 255 row)))
          (word (loghead 16 (logtail shift rail)))
          (earlier (logtail (* 16 (- 256 row)) rail)))
     (implies (and (natp row) (< row 256))
              (equal (logapp 16 word earlier)
                     (logtail shift rail))))
   :hints (("Goal"
            :use ((:instance bitops::logapp-of-logtail (bitops::n 16)
                             (bitops::x (logtail (* 16 (- 255 row)) rail))))
            :in-theory (disable logapp loghead logtail)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-vector-known-word-equals-both-rails
   (implies (integerp word)
            (and (equal (4vec->upper word) word)
                 (equal (4vec->lower word) word)))
   :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local
 (defthm fq468-final-rms-vector-prefix-encodes-both-rails
   (let* ((ram (fq468-final-rms-vector-ram-fsm-output-map))
          (mem (fq468-projection-tile-pin 'memory-seen ram k outs))
          (shift (* 16 (- 256 n)))
          (packed (fq468-final-rms-pack-vector-prefix n frame)))
     (implies (and (natp n) (<= n 256) (fq468-g50-final-rms-vector-frame n k frame outs))
              (and (equal (logtail shift (4vec->upper mem)) packed)
                   (equal (logtail shift (4vec->lower mem)) packed))))
   :hints (("Goal"
            :induct (fq468-g50-final-rms-vector-frame n k frame outs)
            :in-theory (disable fq468-projection-tile-pin fq468-g50-final-rms-vector-cell
                                loghead logtail logapp 4vec->lower 4vec->upper nth
                                (:e fq468-final-rms-vector-ram-fsm-output-map))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use ((:instance fq468-final-rms-vector-fields-are-the-truncated-rails (row (1- n)))
                  (:instance fq468-final-rms-vector-split-one-packed-word
                             (row (1- n)) (rail (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                                  (fq468-final-rms-vector-ram-fsm-output-map) k outs))))
                  (:instance fq468-final-rms-vector-split-one-packed-word
                             (row (1- n)) (rail (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                                  (fq468-final-rms-vector-ram-fsm-output-map) k outs)))))
            :do-not-induct t)
           ("Subgoal *1/1"
            :use fq468-final-rms-vector-rails-are-4096-bits))
   :rule-classes nil))

(defthm fq468-g50-final-rms-resident-vector-is-the-exact-packed-frame
  (let* ((ram (fq468-final-rms-vector-ram-fsm-output-map))
         (mem (fq468-projection-tile-pin 'memory-seen ram k outs))
         (packed (fq468-final-rms-pack-vector-prefix 256 frame)))
    (implies (fq468-g50-final-rms-vector-frame 256 k frame outs)
             (and (unsigned-byte-p 4096 packed) (equal mem packed))))
  :hints (("Goal"
           :use ((:instance fq468-final-rms-vector-prefix-encodes-both-rails (n 256))
                 fq468-final-rms-vector-rails-are-4096-bits
                 (:instance 4vec-fix-is-4vec-of-fields
                            (x (fq468-projection-tile-pin 'memory-seen
                                (fq468-final-rms-vector-ram-fsm-output-map) k outs))))
           :in-theory (e/d (fq468-projection-tile-pin 4vec)
                           (fq468-g50-final-rms-vector-frame fq468-final-rms-pack-vector-prefix
                            4vec-fix-is-4vec-of-fields lhs-eval-zx nth logtail unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
