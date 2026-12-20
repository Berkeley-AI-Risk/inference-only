(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(defsvtv$ fq468-projection-load-ram :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_store_write"
     write-enable :cond write-c :output write-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_count_q"
     write-address :cond address-c :output write-address-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_i"
     write-data :cond data-c :output write-data-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_memory_q"
     memory :cond memory-c :output memory-seen)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_memory_q" next-memory)))))

; Verify the finite array's compiled update before reasoning about any word.
; The vocabulary projection uses the first 256 of the 682 physical slots.
(defund fq468-projection-ram-write-form ()
  (let* ((xbit (cons 1 0))
         (xaddr (cons 1023 0))
         (xword (cons 65535 0))
         (xmemory (cons (1- (expt 2 10912)) 0))
         (address (list 'concat 10 (list 'bit?! 'address-c 'write-address xaddr) 0))
         (word (list 'bit?! 'data-c 'write-data xword))
         (old (list 'bit?! 'memory-c 'memory xmemory))
         (fallback (list 'bitand xbit
                         (list 'bitnot (list 'bitand xbit
                                             (list 'bitor
                                                   (list 'bitnot (list '== xbit (list 'concat 1
                                                                                    (list '== address xaddr) 0)))
                                                   (list '== (list 'signx 16 word) -32768))))))
         (writep (list 'concat 1 (list 'bit?! 'write-c 'write-enable fallback) 0)))
    (list 'concat 10912
          (list '?* writep (list 'partinst (list '* 16 (list 'b- 681 address)) 16 old word)
                old)
          0)))

(defthm fq468-g50-compiled-projection-ram-mux-uses-the-pre-edge-address
  (equal (svex-lookup 'next-memory (svtv->outexprs (fq468-projection-load-ram)))
         (fq468-projection-ram-write-form))
  :hints (("Goal" :in-theory (enable (:e fq468-projection-load-ram)
                                    (:e fq468-projection-ram-write-form)
                                    (:e svtv->outexprs) (:e svex-lookup))))
  :rule-classes nil)

(defund fq468-projection-ram-word (column memory)
  (4vec-part-select (* 16 (- 681 column)) 16 memory))

(local
 (defthm fq468-projection-integer-offset-has-equal-rails
   (implies (integerp offset)
            (and (equal (4vec->upper offset) offset)
                 (equal (4vec->lower offset) offset)
                 (2vec-p offset)
                 (equal (2vec->val offset) offset)))
   :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower 2vec-p 2vec->val)))))

(local
 (defthm fq468-projection-disjoint-ram-words-survive-the-install
   (implies (and (natp read-offset) (natp write-offset)
                 (or (<= (+ read-offset 16) write-offset)
                     (<= (+ write-offset 16) read-offset)))
            (equal (4vec-part-select read-offset 16 (4vec-part-install write-offset 16 memory word))
                   (4vec-part-select read-offset 16 memory)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-part-install 4vec-zero-ext
                                     4vec-concat 4vec-rsh 4vec-shift-core))
           (logbitp-reasoning))
   :rule-classes nil))

(local
 (defthm fq468-projection-ram-word-fits-in-the-finite-packing
   (implies (and (natp offset) (<= (+ offset 16) 10912))
            (equal (4vec-part-select offset 16 (4vec-concat 10912 memory extra))
                   (4vec-part-select offset 16 memory)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat
                                     4vec-rsh 4vec-shift-core))
           (logbitp-reasoning))
   :rule-classes nil))

(local
 (defthm fq468-projection-ram-retains-all-unselected-cells
   (implies (and (natp column) (< column 682)
                 (natp address) (< address 682)
                 (unsigned-byte-p 16 word))
            (equal (fq468-projection-ram-word column
                                            (4vec-part-install (* 16 (- 681 address)) 16 memory word))
                   (if (equal column address) word (fq468-projection-ram-word column memory))))
   :hints (("Goal" :cases ((equal column address) (< column address))
            :use ((:instance fq468-projection-disjoint-ram-words-survive-the-install
                             (read-offset (* 16 (- 681 column))) (write-offset (* 16 (- 681 address)))))
            :in-theory (enable fq468-projection-ram-word 4vec-zero-ext)))))

(local
 (defthm fq468-projection-svex-call-value
   (implies (and (symbolp fn) fn (not (member-eq fn '(quote :var t))))
            (equal (svex-eval (cons fn args) env)
                   (svex-apply fn (svexlist-eval args env))))
   :hints (("Goal" :expand ((svex-eval (cons fn args) env))
            :in-theory (enable svex-kind svex-call->fn svex-call->args fnsym-fix)))))

(local
 (defthm fq468-projection-svex-variable-value
   (implies (and (symbolp key) key (not (eq key t)))
            (equal (svex-eval key env) (svex-env-lookup key env)))
   :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-var->name)))))

(local
 (defthm fq468-projection-ram-mux-selects-the-enabled-branch
   (and (equal (4vec-?* 0 x y) (4vec-fix y))
        (equal (4vec-?* 1 x y) (4vec-fix x))
        (equal (4vec-bit?! -1 x y) (4vec-fix x)))
   :hints (("Goal" :in-theory (enable 4vec-?* 3vec-?* 4vec-bit?! 4vec-bitmux logite)))))

(local
 (defthm fq468-projection-ram-offset-and-port-widths
   (implies (and (unsigned-byte-p 10 address) (unsigned-byte-p 16 word) (unsigned-byte-p 1 write))
            (and (equal (4vec-times 16 (4vec-minus 681 address)) (* 16 (- 681 address)))
                 (equal (4vec-concat 10 address 0) address)
                 (equal (4vec-concat 1 write 0) write)))
   :hints (("Goal" :in-theory (e/d (4vec-times 4vec-minus 4vec-concat
                                   2vec-p 2vec->val 2vec 4vec 4vec->upper 4vec->lower)
                                  (loghead))))
   :rule-classes nil))

(defund fq468-projection-ram-stimulus (write address word memory)
  (list '(memory-c . -1) '(write-c . -1) '(address-c . -1) '(data-c . -1)
        (cons 'memory memory) (cons 'write-enable write) (cons 'write-address address)
        (cons 'write-data word)))

(local
 (defthm fq468-compiled-projection-write-form-value
   (implies (and (unsigned-byte-p 1 write) (unsigned-byte-p 10 address)
                 (unsigned-byte-p 16 word) (4vec-p memory))
            (equal (svex-eval (fq468-projection-ram-write-form)
                              (fq468-projection-ram-stimulus write address word memory))
                   (4vec-concat 10912
                                (if (equal write 1)
                                    (4vec-part-install (* 16 (- 681 address)) 16 memory word)
                                  memory)
                                0)))
   :hints (("Goal" :cases ((equal write 1))
            :use fq468-projection-ram-offset-and-port-widths
            :in-theory (e/d (fq468-projection-ram-write-form fq468-projection-ram-stimulus
                             svexlist-eval svex-eval-of-quoted svex-apply svex-env-lookup)
                            (4vec-part-install 4vec-concat 4vec-?* 4vec-bit?!
                             4vec-minus 4vec-times))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-projection-ram-stv-computes-the-checked-write-form
   (equal (svex-env-lookup 'next-memory
                           (svtv-run (fq468-projection-load-ram) env :include '(next-memory) :boolvars nil))
          (svex-eval (fq468-projection-ram-write-form) env))
   :hints (("Goal" :use fq468-g50-compiled-projection-ram-mux-uses-the-pre-edge-address
            :in-theory (e/d (svtv-run svex-lookup svex-lookup-of-fal-extract svex-lookup-of-cons)
                            ((:e fq468-projection-load-ram) (:e fq468-projection-ram-write-form)
                             fq468-projection-svex-call-value fq468-projection-svex-variable-value
                             svex-eval svex-env-lookup svex-alist-eval acl2::fal-extract))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-projection-ram-stv-updates-exactly-the-addressed-word
  (let* ((env (fq468-projection-ram-stimulus write address word memory))
         (next (svex-env-lookup 'next-memory
                                (svtv-run (fq468-projection-load-ram) env :include '(next-memory) :boolvars nil))))
    (implies (and (unsigned-byte-p 1 write) (unsigned-byte-p 10 address)
                  (unsigned-byte-p 16 word) (4vec-p memory)
                  (natp column) (< column 682)
                  (or (equal write 0) (< address 682)))
             (equal (fq468-projection-ram-word column next)
                    (if (and (equal write 1) (equal column address)) word
                      (fq468-projection-ram-word column memory)))))
  :hints (("Goal" :cases ((equal write 1))
           :use ((:instance fq468-projection-ram-stv-computes-the-checked-write-form
                            (env (fq468-projection-ram-stimulus write address word memory)))
                 fq468-compiled-projection-write-form-value
                 fq468-projection-ram-retains-all-unselected-cells
                 (:instance fq468-projection-ram-word-fits-in-the-finite-packing
                            (offset (* 16 (- 681 column))) (extra 0)
                            (memory (if (equal write 1)
                                        (4vec-part-install (* 16 (- 681 address)) 16 memory word)
                                      memory))))
           :in-theory (e/d (fq468-projection-ram-word)
                           (svtv-run svex-eval svex-env-lookup fq468-projection-ram-stimulus
                            fq468-projection-svex-call-value fq468-projection-svex-variable-value
                            4vec-concat 4vec-part-select 4vec-part-install))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-projection-ram-finite-packing-keeps-both-rails
   (implies (and (unsigned-byte-p 10912 (4vec->upper memory))
                 (unsigned-byte-p 10912 (4vec->lower memory)))
            (equal (4vec-concat 10912 memory 0) (4vec-fix memory)))
   :hints (("Goal" :in-theory (enable 4vec-concat)))))

(local
 (defthm fq468-projection-ram-stv-holds-the-array-without-a-write
   (implies (and (equal (svex-env-lookup 'memory-c env) -1)
                 (equal (svex-env-lookup 'write-c env) -1)
                 (equal (svex-env-lookup 'write-enable env) 0)
                 (equal (svex-env-lookup 'memory env) (4vec hi lo))
                 (unsigned-byte-p 10912 hi) (unsigned-byte-p 10912 lo))
            (equal (svex-env-lookup 'next-memory
                                    (svtv-run (fq468-projection-load-ram) env
                                              :include '(next-memory) :boolvars nil))
                   (4vec hi lo)))
   :hints (("Goal"
            :use (fq468-projection-ram-stv-computes-the-checked-write-form
                  (:instance fq468-projection-ram-finite-packing-keeps-both-rails
                             (memory (svex-env-lookup 'memory env))))
            :in-theory (e/d (fq468-projection-ram-write-form svexlist-eval svex-eval-of-quoted
                             svex-apply)
                            (svtv-run svex-env-lookup 4vec-concat 4vec-?* 4vec-bit?!
                             4vec-part-install))
            :do-not-induct t))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
 (def-svtv-data-export fq468-projection-load-ram-data)
 (make-event
  '(def-svtv-refinement fq468-projection-load-ram fq468-projection-load-ram-data
     :svtv-spec fq468-projection-load-ram-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-ram-install-algebra
     :svtv fq468-projection-load-ram :svtv-spec fq468-projection-load-ram-spec
     :input-vars () :spec-override-vars () :override-vars (write-address write-data)
     :override-var-bindings ((memory (4vec hi lo)) (write-enable 1))
     :lemma-svtv-run-args (:boolvars nil)
     :lemma-defthm defthm
     :lemma-args
     (:hints (("Goal"
               :use ((:instance fq468-g50-projection-ram-stv-updates-exactly-the-addressed-word
                                (write 1) (address write-address) (column write-address)
                                (word write-data) (memory (4vec hi lo))))
               :in-theory (e/d (fq468-projection-ram-word fq468-projection-ram-stimulus
                                svex-env-lookup 4vec-p-when-integerp 4vec-fix)
                               (svtv-run 4vec-part-select))
               :do-not-induct t)))
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select (* 16 (- 681 write-address)) 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (< write-address 682) (unsigned-byte-p 10912 hi) (unsigned-byte-p 10912 lo))
     :concl (equal (4vec-part-select (* 16 (- 681 write-address)) 16 next-memory) write-data)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-native-projection-ram-stores-the-addressed-word
     :svtv-spec-thmname fq468-projection-ram-install-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-ram-hold-algebra
     :svtv fq468-projection-load-ram :svtv-spec fq468-projection-load-ram-spec
     :input-vars () :spec-override-vars ()
     :override-vars (write-enable write-address write-data)
     :override-var-bindings ((memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil)
     :lemma-defthm defthm
     :lemma-args
     (:hints (("Goal"
               :use ((:instance fq468-g50-projection-ram-stv-updates-exactly-the-addressed-word
                                (write write-enable) (address write-address)
                                (word write-data) (memory (4vec hi lo))))
               :in-theory (e/d (fq468-projection-ram-word fq468-projection-ram-stimulus
                                svex-env-lookup 4vec-p-when-integerp 4vec-fix)
                               (svtv-run 4vec-part-select))
               :do-not-induct t)))
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select (* 16 (- 681 column)) 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (natp column) (< column 682)
               (unsigned-byte-p 10912 hi) (unsigned-byte-p 10912 lo)
               (or (equal write-enable 0)
                   (and (< write-address 682) (not (equal column write-address))))
               (integerp (4vec-part-select (* 16 (- 681 column)) 16 (4vec hi lo))))
     :concl (equal (4vec-part-select (* 16 (- 681 column)) 16 next-memory)
                   (4vec-part-select (* 16 (- 681 column)) 16 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-native-projection-ram-retains-an-unselected-word
     :svtv-spec-thmname fq468-projection-ram-hold-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-ram-no-write-algebra
     :svtv fq468-projection-load-ram :svtv-spec fq468-projection-load-ram-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((memory (4vec hi lo)) (write-enable 0))
     :lemma-svtv-run-args (:boolvars nil)
     :lemma-defthm defthm
     :lemma-args
     (:hints (("Goal"
               :use ((:instance fq468-projection-ram-stv-holds-the-array-without-a-write
                                (env (list '(memory-c . -1) '(write-c . -1)
                                           (cons 'memory (4vec hi lo)) '(write-enable . 0)))))
               :in-theory (e/d (svex-env-lookup 4vec-p-when-integerp 4vec-fix 4vec)
                               (svtv-run 4vec-concat))
               :do-not-induct t)))
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select (* 16 (- 681 column)) 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (natp column) (< column 682)
               (unsigned-byte-p 10912 hi) (unsigned-byte-p 10912 lo)
               (integerp (4vec-part-select (* 16 (- 681 column)) 16 (4vec hi lo))))
     :concl (equal (4vec-part-select (* 16 (- 681 column)) 16 next-memory)
                   (4vec-part-select (* 16 (- 681 column)) 16 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-native-projection-ram-holds-without-a-write
     :svtv-spec-thmname fq468-projection-ram-no-write-algebra
     :eliminate-override-vars :all :rule-classes nil)))
