(in-package "SV")

(include-book "projection-activation-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-activation-ram-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-activation-ports ()
  (let ((path "u_machine.u_machine.u_six_layers.u_datapath.u_projection."))
    `(defsvtv$ fq468-projection-activation-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "weight_transfer") take :cond take-test :output weight-take)
          (,(concatenate 'string path "weight_protocol_error") weight-error :cond weight-error-test :output weight-error-seen)
          (,(concatenate 'string path "column_q") col :cond col-test :output column)
          (,(concatenate 'string path "columns_q") cols :cond cols-test :output columns)
          (,(concatenate 'string path "group_q") g :cond g-test :output group)
          (,(concatenate 'string path "groups_q") gs :cond gs-test :output groups)
          (,(concatenate 'string path "activation_store_write") write :cond write-test :output write-seen)
          (,(concatenate 'string path "activation_count_q") write-row :cond write-row-test :output write-row-seen)
          (,(concatenate 'string path "activation_expected_last") last-write :cond last-write-test :output last-load))
         :outputs
         ((,(concatenate 'string path "activation_i") write-word-seen)
          (,(concatenate 'string path "activation_memory_q") memory-seen)
          (,(concatenate 'string path "activation_q") saved-word-seen)
          (,(concatenate 'string path "stream_weight_data") weight-word-seen)
          (,(concatenate 'string path "activation_store_read") read-seen)
          (,(concatenate 'string path "activation_store_read_address") read-row-seen)))))))

(fq468-define-projection-activation-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-activation-ports-data)
 (make-event
  '(def-svtv-refinement fq468-projection-activation-ports fq468-projection-activation-ports-data
    :svtv-spec fq468-projection-activation-ports-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-activation-prefetch-algebra
    :svtv fq468-projection-activation-ports :svtv-spec fq468-projection-activation-ports-spec
    :input-vars () :spec-override-vars () :override-vars (take col g gs write last-write)
    :override-var-bindings ((cols 256) (weight-error 0))
    :unsigned-byte-hyps t :output-vars (read-seen read-row-seen)
    :hyp (and (< col 256) (< g gs))
    :concl (and (equal read-seen
                       (if (or (and (equal write 1) (equal last-write 1))
                               (and (equal take 1) (or (< col 255) (< (+ 1 g) gs)))) 1 0))
                (equal read-row-seen (if (and (equal take 1) (< col 255)) (+ 1 col) 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-activation-prefetch-selects-the-next-column-or-group-zero
    :svtv-spec-thmname fq468-projection-activation-prefetch-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-activation-prime-algebra
    :svtv fq468-projection-activation-ports :svtv-spec fq468-projection-activation-ports-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((take 0) (cols 256) (write 1) (write-row 255))
    :unsigned-byte-hyps t :output-vars (read-seen read-row-seen)
    :concl (and (equal read-seen 1) (equal read-row-seen 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-activation-load-last-write-primes-column-zero
    :svtv-spec-thmname fq468-projection-activation-prime-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-projection-activation-observes-the-physical-ram-and-latch
  (let ((map (fq468-projection-activation-ports-fsm-output-map))
        (ram (fq468-projection-load-ram-fsm-output-map)))
    (and (equal (fq468-frame-buffer-pin map 'write-seen k outs) (fq468-frame-buffer-pin ram 'write-seen k outs))
         (equal (fq468-frame-buffer-pin map 'write-row-seen k outs) (fq468-frame-buffer-pin ram 'write-address-seen k outs))
         (equal (fq468-frame-buffer-pin map 'write-word-seen k outs) (fq468-frame-buffer-pin ram 'write-data-seen k outs))
         (equal (fq468-frame-buffer-pin map 'memory-seen k outs) (fq468-frame-buffer-pin ram 'memory-seen k outs))
         (equal (fq468-frame-buffer-pin map 'memory-seen k outs) (fq468-frame-buffer-pin ram 'next-memory k outs))
         (equal (fq468-frame-buffer-pin map 'memory-seen k outs) (fq468-read-pin 'memory-seen k outs))
         (equal (fq468-frame-buffer-pin map 'saved-word-seen k outs) (fq468-read-pin 'latch-seen k outs))
         (equal (fq468-frame-buffer-pin map 'saved-word-seen k outs) (fq468-read-pin 'next-latch k outs))
         (equal (fq468-frame-buffer-pin map 'saved-word-seen k outs) (fq468-tile-pin 'tile-input k outs))
         (equal (fq468-frame-buffer-pin map 'read-seen k outs) (fq468-read-pin 'read-seen k outs))
         (equal (fq468-frame-buffer-pin map 'read-row-seen k outs) (fq468-read-pin 'address-seen k outs))))
  :hints (("Goal" :in-theory (e/d (fq468-frame-buffer-pin fq468-read-pin fq468-tile-pin
                                   fq468-projection-activation-ports-fsm-output-map
                                   fq468-projection-load-ram-fsm-output-map fq468-memory-edge-fsm-output-map
                                   fq468-tile-edge-fsm-output-map)
                                  (lhs-eval-zx nth))))
  :rule-classes nil)

; A read must address a defined word. Holding a previously primed latch
; requires only its own defined word, with no constraints on the unused address.
(defund fq468-projection-activation-ram-clock (map k envs outs)
  (let ((read (fq468-frame-buffer-pin map 'read-seen k outs))
        (write (fq468-frame-buffer-pin map 'write-seen k outs))
        (address (fq468-frame-buffer-pin map 'read-row-seen k outs)))
    (and (fq468-clock (fq468-projection-load-ram-fsm-constraints) k envs outs)
         (fq468-clock (fq468-memory-edge-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 write)
         (implies (equal write 1)
                  (and (unsigned-byte-p 10 (fq468-frame-buffer-pin map 'write-row-seen k outs))
                       (< (fq468-frame-buffer-pin map 'write-row-seen k outs) 682)
                       (unsigned-byte-p 16 (fq468-frame-buffer-pin map 'write-word-seen k outs))))
         (unsigned-byte-p 1 read)
         (if (equal read 1)
             (and (unsigned-byte-p 8 address)
                  (integerp (fq468-projection-activation-cell address map k outs)))
           (unsigned-byte-p 16 (fq468-frame-buffer-pin map 'saved-word-seen k outs))))))

(local (defthm fq468-projection-activation-rails-reconstruct-the-observed-word
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :in-theory (disable 4vec-fix-is-4vec-of-fields)
           :use ((:instance 4vec-fix-is-4vec-of-fields
                   (x (lhs-eval-zx lhs env))))))))

(local
 (defthm fq468-projection-activation-physical-rails-fit
   (let* ((map (fq468-projection-activation-ports-fsm-output-map))
          (memory (fq468-frame-buffer-pin map 'memory-seen k outs))
          (latch (fq468-frame-buffer-pin map 'saved-word-seen k outs)))
     (and (unsigned-byte-p 10912 (4vec->upper memory))
          (unsigned-byte-p 10912 (4vec->lower memory))
          (unsigned-byte-p 16 (4vec->upper latch))
          (unsigned-byte-p 16 (4vec->lower latch))))
   :hints (("Goal" :in-theory (enable fq468-frame-buffer-pin lhs-eval-zx 4vec-concat 4vec-zero-ext)))
   :rule-classes nil))

(defthm fq468-g50-activation-store-writes-the-selected-column
  (let* ((map (fq468-projection-activation-ports-fsm-output-map))
         (outs (fq468-outputs envs initst))
         (address (fq468-frame-buffer-pin map 'write-row-seen k outs))
         (word (fq468-frame-buffer-pin map 'write-word-seen k outs)))
    (implies (and (fq468-clock (fq468-projection-load-ram-fsm-constraints) k envs outs)
                  (equal (fq468-frame-buffer-pin map 'write-seen k outs) 1)
                  (unsigned-byte-p 10 address) (< address 682)
                  (unsigned-byte-p 16 word))
             (equal (fq468-projection-activation-cell address map (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq468-projection-activation-physical-rails-fit (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-native-projection-ram-stores-the-addressed-word
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-frame-buffer-pin
                                              (fq468-projection-activation-ports-fsm-output-map)
                                              'memory-seen k (fq468-outputs envs initst))))
                            (lo (4vec->lower (fq468-frame-buffer-pin
                                              (fq468-projection-activation-ports-fsm-output-map)
                                              'memory-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-clock fq468-outputs fq468-frame-buffer-pin
                            fq468-projection-activation-cell)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            4vec-part-select 4vec 4vec->upper 4vec->lower unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-activation-store-holds-an-unselected-column
  (let* ((map (fq468-projection-activation-ports-fsm-output-map))
         (outs (fq468-outputs envs initst))
         (write (fq468-frame-buffer-pin map 'write-seen k outs))
         (address (fq468-frame-buffer-pin map 'write-row-seen k outs))
         (word (fq468-frame-buffer-pin map 'write-word-seen k outs))
         (old (fq468-projection-activation-cell column map k outs)))
    (implies (and (natp column) (< column 682)
                  (fq468-clock (fq468-projection-load-ram-fsm-constraints) k envs outs)
                  (integerp old)
                  (or (equal write 0)
                      (and (equal write 1) (unsigned-byte-p 10 address) (< address 682)
                           (not (equal column address)) (unsigned-byte-p 16 word))))
             (equal (fq468-projection-activation-cell column map (+ 2 k) outs) old)))
  :hints (("Goal"
           :cases ((equal (fq468-frame-buffer-pin (fq468-projection-activation-ports-fsm-output-map)
                                                  'write-seen k (fq468-outputs envs initst)) 0))
           :use ((:instance fq468-projection-activation-physical-rails-fit (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-native-projection-ram-holds-without-a-write
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-frame-buffer-pin
                                              (fq468-projection-activation-ports-fsm-output-map)
                                              'memory-seen k (fq468-outputs envs initst))))
                            (lo (4vec->lower (fq468-frame-buffer-pin
                                              (fq468-projection-activation-ports-fsm-output-map)
                                              'memory-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-native-projection-ram-retains-an-unselected-word
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-frame-buffer-pin
                                              (fq468-projection-activation-ports-fsm-output-map)
                                              'memory-seen k (fq468-outputs envs initst))))
                            (lo (4vec->lower (fq468-frame-buffer-pin
                                              (fq468-projection-activation-ports-fsm-output-map)
                                              'memory-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-clock fq468-outputs fq468-frame-buffer-pin
                            fq468-projection-activation-cell)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            4vec-part-select 4vec 4vec->upper 4vec->lower unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-activation-ram-provides-the-read-clock
  (let* ((map (fq468-projection-activation-ports-fsm-output-map))
         (outs (fq468-outputs envs initst))
         (read (fq468-frame-buffer-pin map 'read-seen k outs))
         (address (fq468-frame-buffer-pin map 'read-row-seen k outs)))
    (implies (and (fq468-clock (fq468-memory-edge-fsm-constraints) k envs outs)
                  (unsigned-byte-p 1 read)
                  (if (equal read 1)
                      (and (unsigned-byte-p 8 address)
                           (integerp (fq468-projection-activation-cell address map k outs)))
                    (unsigned-byte-p 16 (fq468-frame-buffer-pin map 'saved-word-seen k outs))))
             (fq468-projection-activation-reader-clock map k outs)))
  :hints (("Goal"
           :use ((:instance fq468-projection-activation-physical-rails-fit (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-enabled-activation-read-loads-the-addressed-cell
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-read-pin 'memory-seen k (fq468-outputs envs initst))))
                            (lo (4vec->lower (fq468-read-pin 'memory-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-disabled-activation-read-holds-the-operand
                            (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-activation-reader-clock
                            fq468-projection-activation-cell fq468-frame-buffer-transfers
                            fq468-frame-buffer-pin fq468-read-pin
                            unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            4vec-part-select 4vec 4vec->upper 4vec->lower
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-last-activation-write-primes-the-physical-operand-latch
  (let* ((map (fq468-projection-activation-ports-fsm-output-map))
         (outs (fq468-outputs envs initst))
         (cell (fq468-projection-activation-cell 0 map k outs)))
    (implies (and (natp k) (< k (len envs))
                  (lhprobe-constraintlist-overridemux-eval (fq468-projection-activation-ports-fsm-constraints)
                                                         (nthcdr k envs) (nthcdr k outs))
                  (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                  (fq468-clock (fq468-memory-edge-fsm-constraints) k envs outs)
                  (equal (fq468-frame-buffer-pin map 'weight-take k outs) 0)
                  (equal (fq468-frame-buffer-pin map 'columns k outs) 256)
                  (equal (fq468-frame-buffer-pin map 'write-seen k outs) 1)
                  (equal (fq468-frame-buffer-pin map 'write-row-seen k outs) 255)
                  (integerp cell))
             (equal (fq468-frame-buffer-pin map 'saved-word-seen (+ 2 k) outs) cell)))
  :hints (("Goal"
           :use ((:instance fq468-g50-activation-load-last-write-primes-column-zero (base-cycle k))
                 fq468-g50-activation-ram-provides-the-read-clock)
           :in-theory (e/d (fq468-outputs fq468-frame-buffer-pin fq468-projection-activation-reader-clock
                            fq468-frame-buffer-transfers)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            fq468-clock fq468-projection-activation-cell
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-activation-ram-provides-the-write-and-read-clock
  (let* ((map (fq468-projection-activation-ports-fsm-output-map))
         (outs (fq468-outputs envs initst))
         (write (fq468-frame-buffer-pin map 'write-seen k outs))
         (address (fq468-frame-buffer-pin map 'write-row-seen k outs)))
    (implies (and (unsigned-byte-p 8 column)
                  (fq468-projection-activation-ram-clock map k envs outs)
                  (implies (not (and (equal write 1) (equal address column)))
                           (integerp (fq468-projection-activation-cell column map k outs))))
             (and (fq468-projection-activation-cell-step column map k outs)
                  (fq468-projection-activation-reader-clock map k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-activation-store-writes-the-selected-column)
                 (:instance fq468-g50-activation-store-holds-an-unselected-column)
                 (:instance fq468-g50-activation-ram-provides-the-read-clock))
           :in-theory (e/d (fq468-projection-activation-ram-clock fq468-projection-activation-cell-step
                            fq468-frame-buffer-transfers unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-frame-buffer-pin fq468-projection-activation-cell
                            fq468-clock fq468-projection-activation-reader-clock))
           :do-not-induct t))
  :rule-classes nil)
