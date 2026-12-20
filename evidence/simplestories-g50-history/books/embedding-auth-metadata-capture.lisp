(in-package "SV")

(include-book "embedding-auth-metadata-tree-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(local (defthm fq468-auth-metadata-cell-is-a-register-word
  (unsigned-byte-p 192 (fq468-auth-metadata-cell address))
  :hints (("Goal" :in-theory (union-theories
                             (theory 'minimal-theory)
                             '(fq468-auth-metadata-cell bitops::unsigned-byte-p-of-loghead
                               (:executable-counterpart nfix)))))))

(defund fq468-auth-rom-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-metadata-rom-fsm-output-map))) (nth k outs)))

(defund fq468-auth-rom-suffix-at (k envs)
  (lhs-eval-zx '((102912 :var ("u_machine" "u_auth" "g_metadata" . "memory") . 0))
               (nth k envs)))

(defund fq468-auth-rom-request (k envs outs)
  (let ((head (fq468-auth-rom-pin 'head-seen k outs))
        (pending (fq468-auth-rom-pin 'pending-seen k outs))
        (source (fq468-auth-rom-pin 'source-seen k outs))
        (ready (fq468-auth-rom-pin 'ready-seen k outs))
        (valid (fq468-auth-rom-pin 'valid-seen k outs)))
    (and (fq468-clock (fq468-auth-metadata-rom-fsm-constraints) k envs outs)
         (fq468-clock (fq468-auth-metadata-edge-fsm-constraints) k envs outs)
         (equal (fq468-auth-rom-suffix-at k envs) *fq468-auth-metadata-rom-suffix*)
         (unsigned-byte-p 18 head) (<= 213744 head) (< head 214248)
         (equal (fq468-auth-rom-pin 'lock-seen k outs) 1)
         (equal (fq468-auth-rom-pin 'fault-seen k outs) 0)
         (equal (fq468-auth-rom-pin 'head-valid-seen k outs) 1)
         (unsigned-byte-p 6 pending) (< pending 32)
         (unsigned-byte-p 3 source)
         (unsigned-byte-p 1 ready) (unsigned-byte-p 1 valid)
         (or (equal valid 0) (and (< 0 pending) (logbitp 2 source) (equal ready 1))))))

(local (defthm fq468-auth-rom-clock-index
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-first-sample-is-override-free-in-a-qualified-ROM-clock
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-g50-the-metadata-router-supplies-the-ROM-address-and-read-enable
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-auth-rom-request k envs outs)
             (and (equal (fq468-auth-rom-pin 'read-enable-seen k outs) 1)
                  (equal (fq468-auth-rom-pin 'address-seen k outs)
                         (- (fq468-auth-rom-pin 'head-seen k outs) 211920)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-metadata-head-selects-the-physical-rom-address-when-admitted
                    (base-cycle k))
                 (:instance fq468-first-sample-is-override-free-in-a-qualified-ROM-clock
                    (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-outputs fq468-auth-rom-request fq468-auth-rom-pin fq468-clock
                            fq468-auth-metadata-rom-fsm-output-map fq468-auth-metadata-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            fq468-auth-rom-suffix-at lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(local (fgl::def-fgl-thm fq468-embedding-head-selects-a-complete-ROM-address-band
  :hyp (and (unsigned-byte-p 18 head) (<= 213744 head) (< head 214248))
  :concl (let* ((address (- head 211920)) (offset (loghead 8 address)))
           (and (unsigned-byte-p 8 offset)
                (< offset 256)
                (implies (< address 2048) (equal (logapp 8 offset 7) address))
                (implies (and (<= 2048 address) (< address 2304))
                         (equal (logapp 8 offset 8) address))
                (implies (<= 2304 address)
                         (and (< offset 24) (equal (logapp 8 offset 9) address)))))
  :rule-classes nil))

(defmacro fq468-auth-rom-address-band (name reads low high)
  `(local
    (defthm ,name
      (let* ((outs (fq468-outputs envs initst))
             (address (- (fq468-auth-rom-pin 'head-seen k outs) 211920)))
        (implies (and (fq468-auth-rom-request k envs outs)
                      (<= ,low address) (< address ,high))
                 (equal (fq468-auth-rom-pin 'data (+ 2 k) outs)
                        (fq468-auth-metadata-cell address))))
      :hints (("Goal"
               :use (fq468-auth-rom-clock-index
                     fq468-g50-the-metadata-router-supplies-the-ROM-address-and-read-enable
                     (:instance fq468-embedding-head-selects-a-complete-ROM-address-band
                       (head (fq468-auth-rom-pin 'head-seen k (fq468-outputs envs initst))))
                     (:instance ,reads
                       (base-cycle k) (base-cycle+2 (+ 2 k))
                       (offset (loghead 8 (- (fq468-auth-rom-pin 'head-seen k (fq468-outputs envs initst)) 211920))))
                     (:instance fq468-metadata-latch-reference-trees-select-the-pinned-rom-cells
                       (offset (loghead 8 (- (fq468-auth-rom-pin 'head-seen k (fq468-outputs envs initst)) 211920)))))
               :in-theory (e/d (fq468-outputs fq468-clock fq468-auth-rom-request fq468-auth-rom-pin
                                fq468-auth-rom-suffix-at fq468-auth-metadata-rom-fsm-output-map)
                               (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                                lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                logapp loghead logbitp floor oddp
                                fq468-auth-metadata-cell fq468-auth-metadata-tree-lookup))
               :do-not-induct t))
      :rule-classes nil)))

(fq468-auth-rom-address-band fq468-g50-metadata-latches-in-first-embedding-band
                             fq468-g50-metadata-rom-addresses-1792-through-2047 1824 2048)
(fq468-auth-rom-address-band fq468-g50-metadata-latches-in-second-embedding-band
                             fq468-g50-metadata-rom-addresses-2048-through-2303 2048 2304)
(fq468-auth-rom-address-band fq468-g50-metadata-latches-in-third-embedding-band
                             fq468-g50-metadata-rom-addresses-2304-through-2327 2304 2328)

(local (defthm fq468-auth-rom-request-selects-an-embedding-word
  (implies (fq468-auth-rom-request k envs outs)
           (and (integerp (fq468-auth-rom-pin 'head-seen k outs))
                (<= 213744 (fq468-auth-rom-pin 'head-seen k outs))
                (< (fq468-auth-rom-pin 'head-seen k outs) 214248)))
  :hints (("Goal" :in-theory (enable fq468-auth-rom-request unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defthm fq468-g50-admitted-embedding-header-loads-the-pinned-model-word
  (let* ((outs (fq468-outputs envs initst))
         (head (fq468-auth-rom-pin 'head-seen k outs)))
    (implies (fq468-auth-rom-request k envs outs)
             (and (equal (fq468-auth-rom-pin 'read-enable-seen k outs) 1)
                  (unsigned-byte-p 192 (fq468-auth-rom-pin 'data (+ 2 k) outs))
                  (equal (fq468-auth-expand-metadata 8 (fq468-auth-rom-pin 'data (+ 2 k) outs))
                         (nth (- head 213744) *fq468-pinned-embedding-metadata-words*)))))
  :hints (("Goal"
           :use (fq468-g50-the-metadata-router-supplies-the-ROM-address-and-read-enable
                 fq468-g50-metadata-latches-in-first-embedding-band
                 fq468-g50-metadata-latches-in-second-embedding-band
                 fq468-g50-metadata-latches-in-third-embedding-band
                 (:instance fq468-auth-rom-request-selects-an-embedding-word
                    (outs (fq468-outputs envs initst)))
                 (:instance fq468-guarded-metadata-rom-decodes-the-pinned-embedding-word
                    (word (fq468-auth-rom-pin 'head-seen k (fq468-outputs envs initst)))))
           :in-theory (disable fq468-outputs fq468-auth-rom-request fq468-auth-rom-pin nth
                               fq468-auth-metadata-cell fq468-auth-expand-metadata)
           :do-not-induct t))
  :rule-classes nil)
