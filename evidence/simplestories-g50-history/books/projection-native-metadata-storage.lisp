(in-package "SV")

(include-book "projection-native-metadata-read" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-metadata-known-pair-p (fields)
  (and (integerp (car fields)) (integerp (cdr fields))))

(defund fq468-g50-projection-tile-store-clock (tile row k envs outs)
  (let ((view (fq468-g50-projection-metadata-tile-view tile)))
    (and (fq468-clock (fq468-g50-projection-metadata-tile-constraints tile) k envs outs)
         (unsigned-byte-p 1 (fq468-frame-buffer-pin view 'write-seen k outs))
         (unsigned-byte-p 4 (fq468-frame-buffer-pin view 'write-row-seen k outs))
         (implies (fq468-frame-buffer-transfers :write nil row view k outs)
                  (and (unsigned-byte-p 8 (fq468-frame-buffer-pin view 'write-exponent k outs))
                       (unsigned-byte-p 16 (fq468-frame-buffer-pin view 'write-multiplier k outs)))))))

(local (defthm fq468-projection-metadata-storage-reconstructs-the-sampled-rails
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defmacro fq468-prove-projection-tile-store-clock (tile)
  (let* ((stem (concatenate 'string "FQ468-G50-TILE-" (str::natstr tile) "-METADATA-"))
         (map (intern-in-package-of-symbol (concatenate 'string stem "PORTS-FSM-OUTPUT-MAP") 'fq468))
         (store (intern-in-package-of-symbol (concatenate 'string stem "WRITES-THE-SELECTED-ROW") 'fq468))
         (hold (intern-in-package-of-symbol (concatenate 'string stem "HOLDS-AN-UNSELECTED-ROW") 'fq468))
         (rails (intern-in-package-of-symbol (concatenate 'string stem "STORE-RAIL-WIDTHS") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string stem "STORE-REGISTER-ALIASES") 'fq468))
         (lemma (intern-in-package-of-symbol (concatenate 'string stem "STORE-SAMPLE-TRANSITION") 'fq468))
         (outs '(fq468-outputs envs initst))
         (exps `(fq468-frame-buffer-pin (,map) 'exponent-bank k ,outs))
         (muls `(fq468-frame-buffer-pin (,map) 'multiplier-bank k ,outs)))
    `(progn
       (local (defthm ,rails
         (let ((exps (fq468-frame-buffer-pin (,map) 'exponent-bank k outs))
               (muls (fq468-frame-buffer-pin (,map) 'multiplier-bank k outs)))
           (and (unsigned-byte-p 128 (4vec->upper exps))
                (unsigned-byte-p 128 (4vec->lower exps))
                (unsigned-byte-p 256 (4vec->upper muls))
                (unsigned-byte-p 256 (4vec->lower muls))))
         :hints (("Goal" :in-theory (enable fq468-frame-buffer-pin lhs-eval-zx
                                           4vec-concat 4vec-zero-ext unsigned-byte-p integer-range-p)))
         :rule-classes nil))
       (local (defthm ,alias
         (let ((view (,map)))
           (and (equal (cadr (hons-get 'next-ex-bank view)) (cadr (hons-get 'exponent-bank view)))
                (equal (cadr (hons-get 'next-mu-bank view)) (cadr (hons-get 'multiplier-bank view)))))
         :hints (("Goal" :in-theory (enable ,map)))
         :rule-classes nil))
       (local (defthm ,lemma
         (let* ((outs ,outs)
                (view (fq468-g50-projection-metadata-tile-view ,tile))
                (old (fq468-projection-metadata-bank-row 16 row view k outs)))
           (implies (and (unsigned-byte-p 4 row)
                         (fq468-g50-projection-tile-store-clock ,tile row k envs outs)
                         (or (fq468-frame-buffer-transfers :write nil row view k outs)
                             (fq468-projection-metadata-known-pair-p old)))
                    (and (fq468-projection-metadata-bank-clock 16 row view k outs)
                         (fq468-projection-metadata-known-pair-p
                          (fq468-projection-metadata-bank-row 16 row view (+ 2 k) outs)))))
         :hints (("Goal"
                  :use (,alias (:instance ,rails (outs ,outs))
                        (:instance ,store (base-cycle k) (base-cycle+2 (+ 2 k)))
                        (:instance ,hold (base-cycle k) (base-cycle+2 (+ 2 k)) (lane row)
                                   (exp-hi (4vec->upper ,exps)) (exp-lo (4vec->lower ,exps))
                                   (mul-hi (4vec->upper ,muls)) (mul-lo (4vec->lower ,muls))))
                  :in-theory (e/d (fq468-outputs fq468-clock fq468-frame-buffer-pin
                                   fq468-frame-buffer-transfers fq468-projection-metadata-known-pair-p
                                   fq468-projection-metadata-bank-clock fq468-projection-metadata-bank-row
                                   fq468-projection-metadata-write-data fq468-g50-projection-tile-store-clock
                                   fq468-g50-projection-metadata-tile-view fq468-g50-projection-metadata-tile-constraints
                                   unsigned-byte-p integer-range-p)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                                   4vec 4vec->upper 4vec->lower 4vec-part-select
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
                  :do-not-induct t))
         :rule-classes nil)))))

(fq468-prove-projection-tile-store-clock 0)
(fq468-prove-projection-tile-store-clock 1)
(fq468-prove-projection-tile-store-clock 2)
(fq468-prove-projection-tile-store-clock 3)

(defthm fq468-g50-projection-tile-store-clock-materializes-the-row-transition
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-metadata-tile-view tile)))
    (implies (and (unsigned-byte-p 2 tile) (unsigned-byte-p 4 row)
                  (fq468-g50-projection-tile-store-clock tile row k envs outs)
                  (or (fq468-frame-buffer-transfers :write nil row view k outs)
                      (fq468-projection-metadata-known-pair-p
                       (fq468-projection-metadata-bank-row 16 row view k outs))))
             (and (fq468-projection-metadata-bank-clock 16 row view k outs)
                  (fq468-projection-metadata-known-pair-p
                   (fq468-projection-metadata-bank-row 16 row view (+ 2 k) outs)))))
  :hints (("Goal" :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :use (fq468-g50-tile-0-metadata-store-sample-transition
                 fq468-g50-tile-1-metadata-store-sample-transition
                 fq468-g50-tile-2-metadata-store-sample-transition
                 fq468-g50-tile-3-metadata-store-sample-transition)
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-frame-buffer-transfers fq468-g50-projection-tile-store-clock
                            fq468-g50-projection-metadata-tile-view fq468-projection-metadata-bank-clock
                            fq468-projection-metadata-known-pair-p fq468-projection-metadata-bank-row))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-g50-projection-tile-store-window (n tile row k envs outs)
  (if (zp n) t
    (and (fq468-g50-projection-tile-store-clock tile row k envs outs)
         (fq468-g50-projection-tile-store-window (1- n) tile row (+ 2 k) envs outs))))

(local (defthm fq468-projection-known-tile-row-materializes-the-store-window
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-metadata-tile-view tile)))
    (implies (and (natp n) (natp k)
                  (unsigned-byte-p 2 tile) (unsigned-byte-p 4 row)
                  (fq468-projection-metadata-known-pair-p (fq468-projection-metadata-bank-row 16 row view k outs))
                  (fq468-g50-projection-tile-store-window n tile row k envs outs))
             (and (fq468-projection-metadata-bank-window n 16 row view k outs)
                  (fq468-projection-metadata-known-pair-p
                   (fq468-projection-metadata-bank-row 16 row view (fq468-after-clocks n k) outs)))))
  :hints (("Goal" :induct (fq468-g50-projection-tile-store-window n tile row k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-g50-projection-tile-store-window fq468-projection-metadata-bank-window
                            fq468-after-clocks)
                           (fq468-outputs fq468-projection-metadata-bank-row
                            fq468-projection-metadata-known-pair-p fq468-projection-metadata-bank-clock
                            fq468-g50-projection-metadata-tile-view fq468-g50-projection-tile-store-clock))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-projection-tile-store-clock-materializes-the-row-transition))
  :rule-classes nil))

(defthm fq468-g50-first-tile-metadata-write-establishes-the-physical-bank-window
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-metadata-tile-view tile)))
    (implies (and (posp n) (natp k)
                  (unsigned-byte-p 2 tile) (unsigned-byte-p 4 row)
                  (fq468-frame-buffer-transfers :write nil row view k outs)
                  (fq468-g50-projection-tile-store-window n tile row k envs outs))
             (and (fq468-projection-metadata-bank-window n 16 row view k outs)
                  (fq468-projection-metadata-known-pair-p
                   (fq468-projection-metadata-bank-row 16 row view (fq468-after-clocks n k) outs)))))
  :hints (("Goal"
           :use (fq468-g50-projection-tile-store-clock-materializes-the-row-transition
                 (:instance fq468-projection-known-tile-row-materializes-the-store-window
                            (n (1- n)) (k (+ 2 k))))
           :expand ((fq468-g50-projection-tile-store-window n tile row k envs (fq468-outputs envs initst))
                    (fq468-projection-metadata-bank-window
                     n 16 row (fq468-g50-projection-metadata-tile-view tile) k (fq468-outputs envs initst))
                    (fq468-after-clocks n k))
           :in-theory (disable fq468-g50-projection-tile-store-window fq468-projection-metadata-bank-window
                               fq468-after-clocks fq468-projection-metadata-bank-row fq468-outputs
                               fq468-projection-metadata-known-pair-p fq468-projection-metadata-bank-clock
                               fq468-g50-projection-metadata-tile-view fq468-g50-projection-tile-store-clock)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-projection-header-store-clock (row k envs outs)
  (let* ((view (fq468-projection-metadata-header-edge-fsm-output-map))
         (rise (+ 1 k))
         (write (fq468-frame-buffer-pin view 'write-seen k outs))
         (index (fq468-frame-buffer-pin view 'write-row-seen k outs))
         (exponent (fq468-frame-buffer-pin view 'write-exponent k outs))
         (multiplier (fq468-frame-buffer-pin view 'write-multiplier k outs)))
    (and (fq468-clock (fq468-projection-metadata-header-edge-fsm-constraints) k envs outs)
         (equal (fq468-frame-buffer-pin view 'reset-seen k outs) 1)
         (equal (fq468-frame-buffer-pin view 'rise-reset-seen rise outs) 1)
         (unsigned-byte-p 1 write) (unsigned-byte-p 7 index)
         (equal (fq468-frame-buffer-pin view 'rise-write-seen rise outs) write)
         (implies (equal write 1) (unsigned-byte-p 6 index))
         (implies (and (equal write 1) (equal index row))
                  (and (unsigned-byte-p 8 exponent) (unsigned-byte-p 16 multiplier)
                       (equal (fq468-frame-buffer-pin view 'rise-exponent-seen rise outs) exponent)
                       (equal (fq468-frame-buffer-pin view 'rise-multiplier-seen rise outs) multiplier))))))

(local (defthm fq468-projection-header-bank-rails-have-the-native-widths
  (let* ((view (fq468-projection-metadata-header-edge-fsm-output-map))
         (exps (fq468-frame-buffer-pin view 'exponent-bank k outs))
         (muls (fq468-frame-buffer-pin view 'multiplier-bank k outs)))
    (and (unsigned-byte-p 512 (4vec->upper exps))
         (unsigned-byte-p 512 (4vec->lower exps))
         (unsigned-byte-p 1024 (4vec->upper muls))
         (unsigned-byte-p 1024 (4vec->lower muls))))
  :hints (("Goal" :in-theory (enable fq468-frame-buffer-pin lhs-eval-zx
                                     4vec-concat 4vec-zero-ext unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-projection-header-store-register-aliases
  (let ((view (fq468-projection-metadata-header-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'next-ex-bank view)) (cadr (hons-get 'exponent-bank view)))
         (equal (cadr (hons-get 'next-mu-bank view)) (cadr (hons-get 'multiplier-bank view)))))
  :hints (("Goal" :in-theory (enable fq468-projection-metadata-header-edge-fsm-output-map)))
  :rule-classes nil))

(defthm fq468-g50-projection-header-store-clock-materializes-the-row-transition
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-projection-metadata-header-edge-fsm-output-map)))
    (implies (and (unsigned-byte-p 6 row)
                  (fq468-g50-projection-header-store-clock row k envs outs)
                  (or (fq468-frame-buffer-transfers :write nil row view k outs)
                      (fq468-projection-metadata-known-pair-p
                       (fq468-projection-metadata-bank-row 64 row view k outs))))
             (and (fq468-projection-metadata-bank-clock 64 row view k outs)
                  (fq468-projection-metadata-known-pair-p
                   (fq468-projection-metadata-bank-row 64 row view (+ 2 k) outs)))))
  :hints (("Goal"
           :use (fq468-projection-header-store-register-aliases
                 (:instance fq468-projection-header-bank-rails-have-the-native-widths
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-metadata-stores-the-reader-fields-in-the-header-row
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-projection-metadata-store-preserves-an-unselected-header-row
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)) (lane row)
                            (exp-hi (4vec->upper (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'exponent-bank k (fq468-outputs envs initst))))
                            (exp-lo (4vec->lower (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'exponent-bank k (fq468-outputs envs initst))))
                            (mul-hi (4vec->upper (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'multiplier-bank k (fq468-outputs envs initst))))
                            (mul-lo (4vec->lower (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'multiplier-bank k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-frame-buffer-pin fq468-frame-buffer-transfers
                            fq468-projection-metadata-known-pair-p fq468-projection-metadata-bank-clock
                            fq468-projection-metadata-bank-row fq468-projection-metadata-write-data
                            fq468-g50-projection-header-store-clock unsigned-byte-p integer-range-p
                            acl2::loghead-identity)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            4vec 4vec->upper 4vec->lower 4vec-part-select loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-header-publishes-the-addressed-known-row
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-projection-metadata-header-edge-fsm-output-map))
         (lanes (fq468-frame-buffer-pin view 'stream-lanes k outs))
         (fields (fq468-projection-metadata-bank-row 64 row view k outs)))
    (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 7 lanes) (< row lanes)
                  (equal (fq468-frame-buffer-pin view 'header-valid k outs) 1)
                  (fq468-clock (fq468-projection-metadata-header-edge-fsm-constraints) k envs outs)
                  (fq468-projection-metadata-known-pair-p fields))
             (equal (fq468-projection-header-row row view k outs) fields)))
  :hints (("Goal"
           :use ((:instance fq468-projection-header-bank-rails-have-the-native-widths
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-header-publishes-the-stored-row-and-zero-padding
                            (base-cycle k) (lane row)
                            (exp-hi (4vec->upper (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'exponent-bank k (fq468-outputs envs initst))))
                            (exp-lo (4vec->lower (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'exponent-bank k (fq468-outputs envs initst))))
                            (mul-hi (4vec->upper (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'multiplier-bank k (fq468-outputs envs initst))))
                            (mul-lo (4vec->lower (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'multiplier-bank k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-frame-buffer-pin fq468-projection-header-row
                            fq468-projection-metadata-known-pair-p fq468-projection-metadata-bank-row)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            4vec 4vec->upper 4vec->lower 4vec-part-select
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-g50-projection-header-store-window (n row k envs outs)
  (if (zp n) t
    (and (fq468-g50-projection-header-store-clock row k envs outs)
         (fq468-g50-projection-header-store-window (1- n) row (+ 2 k) envs outs))))

(local (defthm fq468-projection-known-header-row-materializes-the-store-window
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-projection-metadata-header-edge-fsm-output-map)))
    (implies (and (natp n) (natp k) (unsigned-byte-p 6 row)
                  (fq468-projection-metadata-known-pair-p (fq468-projection-metadata-bank-row 64 row view k outs))
                  (fq468-g50-projection-header-store-window n row k envs outs))
             (and (fq468-projection-metadata-bank-window n 64 row view k outs)
                  (fq468-projection-metadata-known-pair-p
                   (fq468-projection-metadata-bank-row 64 row view (fq468-after-clocks n k) outs)))))
  :hints (("Goal" :induct (fq468-g50-projection-header-store-window n row k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-g50-projection-header-store-window fq468-projection-metadata-bank-window
                            fq468-after-clocks)
                           (fq468-outputs fq468-projection-metadata-bank-row
                            fq468-projection-metadata-known-pair-p fq468-projection-metadata-bank-clock
                            fq468-g50-projection-header-store-clock))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-projection-header-store-clock-materializes-the-row-transition))
  :rule-classes nil))

(defthm fq468-g50-first-header-metadata-write-establishes-the-physical-bank-window
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-projection-metadata-header-edge-fsm-output-map)))
    (implies (and (posp n) (natp k) (unsigned-byte-p 6 row)
                  (fq468-frame-buffer-transfers :write nil row view k outs)
                  (fq468-g50-projection-header-store-window n row k envs outs))
             (and (fq468-projection-metadata-bank-window n 64 row view k outs)
                  (fq468-projection-metadata-known-pair-p
                   (fq468-projection-metadata-bank-row 64 row view (fq468-after-clocks n k) outs)))))
  :hints (("Goal"
           :use (fq468-g50-projection-header-store-clock-materializes-the-row-transition
                 (:instance fq468-projection-known-header-row-materializes-the-store-window
                            (n (1- n)) (k (+ 2 k))))
           :expand ((fq468-g50-projection-header-store-window n row k envs (fq468-outputs envs initst))
                    (fq468-projection-metadata-bank-window
                     n 64 row (fq468-projection-metadata-header-edge-fsm-output-map) k (fq468-outputs envs initst))
                    (fq468-after-clocks n k))
           :in-theory (disable fq468-g50-projection-header-store-window fq468-projection-metadata-bank-window
                               fq468-after-clocks fq468-projection-metadata-bank-row fq468-outputs
                               fq468-projection-metadata-known-pair-p fq468-projection-metadata-bank-clock
                               fq468-g50-projection-header-store-clock
                               (:executable-counterpart fq468-projection-metadata-header-edge-fsm-output-map))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-header-write-data-is-the-reader-output
  (let ((header (fq468-projection-metadata-header-edge-fsm-output-map))
        (reader (fq468-projection-metadata-reader-edge-fsm-output-map)))
    (equal (fq468-projection-metadata-write-data header k outs)
           (cons (fq468-frame-buffer-pin reader 'metadata-exponent k outs)
                 (fq468-frame-buffer-pin reader 'metadata-multiplier k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-metadata-write-data fq468-frame-buffer-pin
                            fq468-projection-metadata-header-edge-fsm-output-map
                            fq468-projection-metadata-reader-edge-fsm-output-map)
                           (lhs-eval-zx nth))))
  :rule-classes nil)
