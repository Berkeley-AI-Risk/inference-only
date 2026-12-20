(in-package "SV")

(include-book "projection-scratch-memory-sampled" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "residual-ports-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-projection-scratch-memory residual-hidden "u_hidden_state" 256 8))

(local (defthm fq468-residual-hidden-memory-probe-reconstructs-the-word
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal"
           :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(fq468-define-projection-scratch-sampled-events residual-hidden 256 8)

(defthm fq468-g50-residual-observes-the-physical-hidden-read-pins
  (let ((ram (fq468-projection-residual-hidden-scratch-fsm-output-map))
        (residual (fq468-residual-ports-fsm-output-map)))
    (and (equal (fq468-frame-buffer-pin residual 'hread k outs)
                (fq468-frame-buffer-pin ram 'read-seen k outs))
         (equal (fq468-frame-buffer-pin residual 'hrow k outs)
                (fq468-frame-buffer-pin ram 'read-row-seen k outs))
         (equal (fq468-frame-buffer-pin residual 'hw-seen k outs)
                (fq468-frame-buffer-pin ram 'next-read-word k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-frame-buffer-pin fq468-projection-residual-hidden-scratch-fsm-output-map
                            fq468-residual-ports-fsm-output-map)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-residual-hidden-load-returns-its-physical-memory-word
  (let* ((outs (fq468-outputs envs initst))
         (ram (fq468-projection-residual-hidden-scratch-fsm-output-map))
         (residual (fq468-residual-ports-fsm-output-map))
         (row (fq468-frame-buffer-pin residual 'hrow k outs))
         (memory (fq468-frame-buffer-pin ram 'memory-seen k outs))
         (word (fq468-projection-scratch-indexed-cell ram 256 row k outs)))
    (implies (and (natp k)
                  (fq468-projection-scratch-sampled-read
                   ram (fq468-projection-residual-hidden-scratch-fsm-constraints) 8 k envs outs)
                  (unsigned-byte-p 4096 (4vec->upper memory)) (unsigned-byte-p 4096 (4vec->lower memory))
                  (integerp word))
             (equal (fq468-frame-buffer-pin residual 'hw-seen (+ 2 k) outs) word)))
  :hints (("Goal"
           :use (fq468-projection-residual-hidden-scratch-sampled-cell-read
                 (:instance fq468-g50-residual-observes-the-physical-hidden-read-pins
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-residual-observes-the-physical-hidden-read-pins
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (disable (tau-system) fq468-outputs fq468-frame-buffer-pin
                               fq468-projection-scratch-indexed-cell fq468-projection-scratch-sampled-read
                               4vec->upper 4vec->lower unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
