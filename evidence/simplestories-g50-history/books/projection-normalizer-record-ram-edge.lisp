(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The physical port carries all 50 raw bits. Work with the stored bit pattern
; here; the normalizer interprets the raw value and exponent as signed on read.
(local (fgl::def-fgl-thm fq468-projection-packed-record-fits-the-slot
  :hyp (and (unsigned-byte-p 50 raw) (unsigned-byte-p 8 exp))
  :concl (and (equal (4vec-concat 50 raw exp) (logapp 50 raw exp))
              (equal (4vec-zero-ext 58 (logapp 50 raw exp))
                     (logapp 50 raw exp)))))

(local (fgl::def-fgl-thm fq468-projection-record-enable-fits-its-wire
  :hyp (unsigned-byte-p 1 write)
  :concl (equal (4vec-concat 1 write 0) write)))

(local (defthm fq468-projection-record-enable-is-boolean
  (implies (unsigned-byte-p 1 write) (or (equal write 0) (equal write 1)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (fgl::def-fgl-thm fq468-projection-record-ram-addresses-the-selected-slot
  :hyp (unsigned-byte-p 10 row)
  :concl (equal (4vec-times 58 (4vec-minus 681 (4vec-concat 10 row 0)))
                (* 58 (- 681 row)))))

(local (fgl::def-fgl-thm fq468-projection-record-address-bounds
  :hyp (and (unsigned-byte-p 10 row) (< row 682))
  :concl (and (natp (* 58 (- 681 row)))
              (<= (+ 58 (* 58 (- 681 row))) 39556))))

(local (defthm fq468-projection-record-select-stays-below-the-ram-width
  (implies (and (natp lsb) (<= (+ lsb 58) 39556))
           (equal (4vec-part-select lsb 58 (4vec-concat 39556 memory tail))
                  (4vec-part-select lsb 58 memory)))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-rsh
                                    4vec-shift-core 4vec-concat 2vec->val
                                    4vec->upper 4vec->lower
                                    bitops::logbitp-of-loghead-split
                                    bitops::logbitp-of-logapp-split))
          (bitops::logbitp-reasoning))))

(local (defthm fq468-projection-record-select-returns-the-installed-word
  (implies (natp lsb)
           (equal (4vec-part-select lsb 58 (4vec-part-install lsb 58 memory word))
                  (4vec-zero-ext 58 word)))
  :hints (("Goal"
           :use ((:instance 4vec-part-select-of-install (width 58) (in memory) (val word)))
           :in-theory (e/d (2vec-p 2vec->val 4vec->upper 4vec->lower)
                           (4vec-part-select-of-install))))))

(local (defthm fq468-projection-record-read-already-fits-the-output-width
  (implies (natp lsb)
           (equal (4vec-concat 58 (4vec-part-select lsb 58 memory) 0)
                  (4vec-part-select lsb 58 memory)))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat 2vec->val
                                    4vec->upper 4vec->lower)))))

(local (encapsulate nil
  (local (include-book "arithmetic/top-with-meta" :dir :system))
  (defthm fq468-projection-disjoint-record-install-retains-the-watched-word
    (implies (and (natp watch) (natp address)
                  (or (<= (+ watch 58) address) (<= (+ address 58) watch)))
             (equal (4vec-part-select watch 58 (4vec-part-install address 58 memory word))
                    (4vec-part-select watch 58 memory)))
    :hints (("Goal"
             :in-theory (enable 4vec-part-select 4vec-part-install 4vec-zero-ext
                                4vec-rsh 4vec-shift-core 4vec-concat 2vec->val
                                4vec->upper 4vec->lower
                                bitops::logbitp-of-loghead-split bitops::logbitp-of-logapp-split))
            (bitops::logbitp-reasoning)))))

(local (fgl::def-fgl-thm fq468-projection-distinct-record-addresses-do-not-overlap
  :hyp (and (unsigned-byte-p 10 watched) (unsigned-byte-p 10 row) (not (equal watched row)))
  :concl (or (<= (+ 58 (* 58 (- 681 watched))) (* 58 (- 681 row)))
             (<= (+ 58 (* 58 (- 681 row))) (* 58 (- 681 watched))))
  :rule-classes nil))

(defmacro fq468-define-projection-normalizer-record-ram ()
  (let ((path "u_machine.u_machine.u_six_layers.u_datapath.u_normalizer."))
    `(defsvtv$ fq468-projection-normalizer-record-ram :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "record_mem_q") memory :cond memory-c :output memory-seen)
          (,(concatenate 'string path "record_write_enable") write :cond write-c :output write-seen)
          (,(concatenate 'string path "input_row_index_i") row :cond row-c :output row-seen)
          (,(concatenate 'string path "input_raw_i") raw :cond raw-c :output raw-seen)
          (,(concatenate 'string path "input_source_exponent_i") exp :cond exp-c :output exp-seen)
          (,(concatenate 'string path "record_read_enable") read :cond read-c :output read-seen)
          (,(concatenate 'string path "scan_index_q") scan :cond scan-c :output scan-seen)))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs ((,(concatenate 'string path "record_mem_q") next-memory)
                   (,(concatenate 'string path "record_read_q") next-read)))))))

(fq468-define-projection-normalizer-record-ram)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-normalizer-record-ram-data)
 (make-event
  '(def-svtv-refinement fq468-projection-normalizer-record-ram
     fq468-projection-normalizer-record-ram-data
     :svtv-spec fq468-projection-normalizer-record-ram-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-record-write-algebra
     :svtv fq468-projection-normalizer-record-ram
     :svtv-spec fq468-projection-normalizer-record-ram-spec
     :input-vars () :spec-override-vars () :override-vars (row raw exp)
     :override-var-bindings ((write 1))
     :lemma-svtv-run-args (:boolvars nil)
     :lemma-defthm defthm
     :lemma-args (:hints (("Goal"
       :use fq468-projection-record-address-bounds
       :in-theory (e/d (svtv-run fq468-projection-normalizer-record-ram
                        svex-alist-eval-for-symbolic svex-alist-eval svex-eval svexlist-eval
                        svex-apply svex-env-lookup 4vec-?* 3vec-?*)
                       (svtv-run-normalize-irrelevant-inputs
                        unsigned-byte-p 4vec-part-select 4vec-part-install))
       :do-not-induct t)))
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select (* 58 (- 681 row)) 58 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (< row 682)
     :concl (equal (4vec-part-select (* 58 (- 681 row)) 58 next-memory)
                   (logapp 50 raw exp))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-ram-captures-the-raw-value-and-exponent
     :svtv-spec-thmname fq468-projection-normalizer-record-write-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-record-retain-algebra
     :svtv fq468-projection-normalizer-record-ram
     :svtv-spec fq468-projection-normalizer-record-ram-spec
     :input-vars () :spec-override-vars () :override-vars (write row)
     :override-var-bindings ((memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-memory)
     :lemma-defthm defthm
     :lemma-args (:hints (("Goal"
       :cases ((equal write 0) (equal write 1))
       :use (fq468-projection-record-enable-is-boolean
             fq468-projection-record-address-bounds
             (:instance fq468-projection-record-address-bounds (row watched))
             fq468-projection-distinct-record-addresses-do-not-overlap)
       :in-theory (e/d (svtv-run fq468-projection-normalizer-record-ram
                        svex-alist-eval-for-symbolic svex-alist-eval svex-eval svexlist-eval
                        svex-apply svex-env-lookup 4vec-?* 3vec-?* 3vec-fix
                        2vec-p 2vec->val 4vec->upper 4vec->lower)
                       (svtv-run-normalize-irrelevant-inputs unsigned-byte-p 4vec-part-select 4vec-part-install))
       :do-not-induct t)))
     :output-parts ((4vec-part-select (* 58 (- 681 watched)) 58 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (unsigned-byte-p 10 watched) (< watched 682)
               (unsigned-byte-p 39556 hi) (unsigned-byte-p 39556 lo)
               (or (equal write 0) (and (< row 682) (not (equal row watched))))
               (integerp (4vec-part-select (* 58 (- 681 watched)) 58 (4vec hi lo))))
     :concl (equal (4vec-part-select (* 58 (- 681 watched)) 58 next-memory)
                   (4vec-part-select (* 58 (- 681 watched)) 58 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-ram-retains-a-known-unselected-record
     :svtv-spec-thmname fq468-projection-normalizer-record-retain-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-record-read-algebra
     :svtv fq468-projection-normalizer-record-ram
     :svtv-spec fq468-projection-normalizer-record-ram-spec
     :input-vars () :spec-override-vars () :override-vars (scan)
     :override-var-bindings ((read 1) (memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-read)
     :lemma-defthm defthm
     :lemma-args (:hints (("Goal"
       :use ((:instance fq468-projection-record-address-bounds (row scan)))
       :in-theory (e/d (svtv-run fq468-projection-normalizer-record-ram
                        svex-alist-eval-for-symbolic svex-alist-eval svex-eval svexlist-eval
                        svex-apply svex-env-lookup 4vec-?* 3vec-?*)
                       (svtv-run-normalize-irrelevant-inputs unsigned-byte-p 4vec-part-select))
       :do-not-induct t)))
     :hyp (and (< scan 682) (unsigned-byte-p 39556 hi) (unsigned-byte-p 39556 lo)
               (integerp (4vec-part-select (* 58 (- 681 scan)) 58 (4vec hi lo))))
     :concl (equal next-read (4vec-part-select (* 58 (- 681 scan)) 58 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-ram-reads-the-pre-edge-record
     :svtv-spec-thmname fq468-projection-normalizer-record-read-algebra
     :eliminate-override-vars :all :rule-classes nil)))
