(in-package "SV")

(include-book "projection-scratch-memory" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-scratch-indexed-cell (map rows slot k outs)
  (4vec-part-select (* 16 (- (1- rows) slot)) 16 (fq468-frame-buffer-pin map 'memory-seen k outs)))

(defund fq468-projection-scratch-sampled-write (map constraints address-width k envs outs)
  (let ((rise (+ 1 k))
        (enable (fq468-frame-buffer-pin map 'write-seen k outs))
        (row (fq468-frame-buffer-pin map 'write-row-seen k outs))
        (word (fq468-frame-buffer-pin map 'write-word-seen k outs)))
    (and (fq468-clock constraints k envs outs)
         (unsigned-byte-p 1 enable) (unsigned-byte-p address-width row)
         (equal (fq468-frame-buffer-pin map 'rise-write-seen rise outs) enable)
         (equal (fq468-frame-buffer-pin map 'rise-write-row-seen rise outs) row)
         (implies (equal enable 1)
                  (and (unsigned-byte-p 16 word)
                       (equal (fq468-frame-buffer-pin map 'rise-write-word-seen rise outs) word))))))

(defund fq468-projection-scratch-sampled-read (map constraints address-width k envs outs)
  (let ((rise (+ 1 k)) (row (fq468-frame-buffer-pin map 'read-row-seen k outs)))
    (and (fq468-clock constraints k envs outs)
         (equal (fq468-frame-buffer-pin map 'read-seen k outs) 1)
         (equal (fq468-frame-buffer-pin map 'rise-read-seen rise outs) 1)
         (unsigned-byte-p address-width row)
         (equal (fq468-frame-buffer-pin map 'rise-read-row-seen rise outs) row))))

(local (defthm fq468-projection-scratch-memory-rails-reconstruct-the-probe
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defmacro fq468-define-projection-scratch-sampled-events (instance rows address-width)
  (let* ((prefix (concatenate 'string "FQ468-PROJECTION-" (symbol-name instance) "-SCRATCH"))
         (map (intern-in-package-of-symbol (concatenate 'string prefix "-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string prefix "-FSM-CONSTRAINTS") 'fq468))
         (write-edge (intern-in-package-of-symbol (concatenate 'string prefix "-WRITES-CELL") 'fq468))
         (hold-edge (intern-in-package-of-symbol (concatenate 'string prefix "-HOLDS-CELL") 'fq468))
         (read-edge (intern-in-package-of-symbol (concatenate 'string prefix "-READS-CELL") 'fq468))
         (write-clock (intern-in-package-of-symbol (concatenate 'string prefix "-SAMPLED-CELL-UPDATE") 'fq468))
         (read-clock (intern-in-package-of-symbol (concatenate 'string prefix "-SAMPLED-CELL-READ") 'fq468))
         (memory-alias (intern-in-package-of-symbol (concatenate 'string prefix "-MEMORY-ALIAS") 'fq468))
         (width (* 16 rows))
         (outs '(fq468-outputs envs initst))
         (old-memory `(fq468-frame-buffer-pin (,map) 'memory-seen k ,outs))
         (read-slot `(fq468-frame-buffer-pin (,map) 'read-row-seen k ,outs))
         (write-selected `(and (equal (fq468-frame-buffer-pin (,map) 'write-seen k ,outs) 1)
                               (equal (fq468-frame-buffer-pin (,map) 'write-row-seen k ,outs) slot)))
         (step-theory `(e/d (fq468-projection-scratch-indexed-cell fq468-projection-scratch-sampled-write
                             fq468-projection-scratch-sampled-read fq468-frame-buffer-pin fq468-clock fq468-outputs ,map)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower
                             4vec-fix-is-4vec-of-fields lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))))
    `(progn
       (local (defthm ,memory-alias
         (equal (cadr (hons-get 'next-memory (,map))) (cadr (hons-get 'memory-seen (,map))))
         :hints (("Goal" :in-theory (enable ,map)))
         :rule-classes nil))
       (defthm ,write-clock
         (let ((before (fq468-projection-scratch-indexed-cell (,map) ,rows slot k ,outs)))
           (implies (and (natp k) (unsigned-byte-p ,address-width slot)
                         (fq468-projection-scratch-sampled-write (,map) (,constraints) ,address-width k envs ,outs)
                         (or ,write-selected
                             (and (integerp before) (unsigned-byte-p ,width (4vec->upper ,old-memory))
                                  (unsigned-byte-p ,width (4vec->lower ,old-memory)))))
                    (equal (fq468-projection-scratch-indexed-cell (,map) ,rows slot (+ 2 k) ,outs)
                           (if ,write-selected (fq468-frame-buffer-pin (,map) 'write-word-seen k ,outs) before))))
         :hints (("Goal"
                  :use (,memory-alias
                        (:instance ,write-edge (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                        (:instance ,hold-edge (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                          (row slot) (hi (4vec->upper ,old-memory)) (lo (4vec->lower ,old-memory))))
                  :in-theory ,step-theory
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,read-clock
         (let ((before (fq468-projection-scratch-indexed-cell (,map) ,rows ,read-slot k ,outs)))
           (implies (and (natp k) (fq468-projection-scratch-sampled-read (,map) (,constraints) ,address-width k envs ,outs)
                         (integerp before) (unsigned-byte-p ,width (4vec->upper ,old-memory))
                         (unsigned-byte-p ,width (4vec->lower ,old-memory)))
                    (equal (fq468-frame-buffer-pin (,map) 'next-read-word (+ 2 k) ,outs) before)))
         :hints (("Goal"
                  :use ((:instance ,read-edge (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                           (hi (4vec->upper ,old-memory)) (lo (4vec->lower ,old-memory))))
                  :in-theory ,step-theory
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-define-projection-scratch-sampled-events query 256 8)
(fq468-define-projection-scratch-sampled-events key 128 7)
(fq468-define-projection-scratch-sampled-events value 128 7)
