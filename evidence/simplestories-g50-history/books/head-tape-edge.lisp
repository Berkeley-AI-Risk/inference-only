(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-tape-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; The packed SVEX view of the ascending [0:2048] unpacked array puts
; slot 2048 in the lowest twelve bits and slot zero in the highest.
(defmacro fq468-define-head-tape-edge ()
  (let ((p "u_machine.u_machine.u_token_shell."))
    `(defsvtv$ fq468-head-tape-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "tape_count_q") count :cond count-c :output count-seen)
          (,(concatenate 'string p "token_tape_q") tape :cond tape-c :output tape-seen)
          (,(concatenate 'string p "append_transfer") append :cond append-c :output append-seen)
          (,(concatenate 'string p "generated_commit") commit :cond commit-c :output commit-seen)
          (,(concatenate 'string p "completing_winner") token :cond token-c :output token-seen)))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs ((,(concatenate 'string p "token_tape_q") next-tape)))))))

(fq468-define-head-tape-edge)

; Verify the compiler's write equation before doing any word arithmetic.
; Directly bit-blasting the 24,588-bit dynamic installation is unnecessary.
(defund fq468-head-tape-write-form ()
  (let* ((xbit (cons 1 0))
         (xtoken (cons 4095 0))
         (xtape (cons (1- (expt 2 24588)) 0))
         (count (list 'concat 12 (list 'bit?! 'count-c 'count xtoken) 0))
         (token (list 'concat 12 (list 'bit?! 'token-c 'token xtoken) 0))
         (old (list 'bit?! 'tape-c 'tape xtape))
         (offset (list '* 12 (list 'b- 2048 count)))
         (appendp (list 'concat 1
                        (list 'bit?! 'append-c 'append
                              (list 'bitand xtoken (list 'bitand (list 'bitand xtoken (list '< count 2048)) xbit)))
                        0))
         (commitp (list 'concat 1
                        (list 'bit?! 'commit-c 'commit
                              (list 'bitand (list 'bitand xbit (list '< token 4019))
                                    (list '< count 2049)))
                        0)))
    (list 'concat 24588
          (list '?* appendp (list 'partinst offset 12 old xtoken)
                (list '?* commitp (list 'partinst offset 12 old token) old))
          0)))

(defthm fq468-g50-compiled-tape-mux-installs-at-the-pre-edge-count
  (equal (svex-lookup 'next-tape (svtv->outexprs (fq468-head-tape-edge)))
         (fq468-head-tape-write-form))
  :hints (("Goal" :in-theory (enable (:e fq468-head-tape-edge) (:e fq468-head-tape-write-form)
                                    (:e svtv->outexprs) (:e svex-lookup))))
  :rule-classes nil)

(defund fq468-head-tape-stimulus (count commit token tape)
  (list '(append-c . -1) '(commit-c . -1) '(count-c . -1) '(token-c . -1) '(tape-c . -1)
        '(append . 0) (cons 'count count) (cons 'commit commit)
        (cons 'token token) (cons 'tape tape)))

(local
 (defthm fq468-tape-svex-call-value
   (implies (and (symbolp fn) fn (not (member-eq fn '(quote :var t))))
            (equal (svex-eval (cons fn args) env)
                   (svex-apply fn (svexlist-eval args env))))
   :hints (("Goal" :expand ((svex-eval (cons fn args) env))
            :in-theory (enable svex-kind svex-call->fn svex-call->args fnsym-fix)))))

(local
 (defthm fq468-tape-svex-variable-value
   (implies (and (symbolp key) key (not (eq key t)))
            (equal (svex-eval key env) (svex-env-lookup key env)))
   :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-var->name)))))

(local
 (defthm fq468-tape-mux-selects-the-qualified-branch
   (and (equal (4vec-?* 0 x y) (4vec-fix y))
        (equal (4vec-?* 1 x y) (4vec-fix x))
        (equal (4vec-bit?! -1 x y) (4vec-fix x)))
   :hints (("Goal" :in-theory (enable 4vec-?* 3vec-?* 4vec-bit?! 4vec-bitmux logite)))))

(local
 (defthm fq468-tape-offset-and-unsigned-port-widths
   (implies (and (unsigned-byte-p 12 count) (unsigned-byte-p 12 token) (unsigned-byte-p 1 commit))
            (and (equal (4vec-times 12 (4vec-minus 2048 count)) (* 12 (- 2048 count)))
                 (equal (4vec-concat 12 count 0) count)
                 (equal (4vec-concat 12 token 0) token)
                 (equal (4vec-concat 1 commit 0) commit)
                 (equal (4vec-zero-ext 12 token) token)))
   :hints (("Goal" :in-theory (e/d (4vec-times 4vec-minus 4vec-zero-ext 4vec-concat
                                   2vec-p 2vec->val 2vec 4vec 4vec->upper 4vec->lower)
                                  (loghead))))
   :rule-classes nil))

(local
 (defthm fq468-head-tape-write-form-effect
   (implies (and (unsigned-byte-p 12 count) (unsigned-byte-p 12 token)
                 (unsigned-byte-p 1 commit) (4vec-p tape))
            (equal (svex-eval (fq468-head-tape-write-form)
                              (fq468-head-tape-stimulus count commit token tape))
                   (4vec-concat 24588
                     (if (equal commit 1) (fq468-tape-install count token tape) tape) 0)))
   :hints (("Goal" :cases ((equal commit 1))
            :use fq468-tape-offset-and-unsigned-port-widths
            :in-theory (e/d (fq468-head-tape-write-form fq468-head-tape-stimulus
                             fq468-tape-install svexlist-eval svex-eval-of-quoted svex-apply
                             svex-env-lookup)
                            (4vec-part-install 4vec-concat 4vec-?* 4vec-bit?!
                             4vec-minus 4vec-times))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-tape-stv-evaluates-the-checked-expression
   (equal (svex-env-lookup 'next-tape (svtv-run (fq468-head-tape-edge) env))
          (svex-eval (fq468-head-tape-write-form) env))
   :hints (("Goal" :use fq468-g50-compiled-tape-mux-installs-at-the-pre-edge-count
            :in-theory (e/d (svtv-run)
                            ((:e fq468-head-tape-edge) (:e fq468-head-tape-write-form)
                             fq468-tape-svex-call-value fq468-tape-svex-variable-value
                             svex-eval svex-lookup svex-env-lookup svex-alist-eval))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-generated-tape-stv-updates-just-the-selected-slot
  (let* ((env (fq468-head-tape-stimulus count commit token tape))
         (next (svex-env-lookup 'next-tape (svtv-run (fq468-head-tape-edge) env))))
    (implies (and (natp slot) (< slot 2049) (unsigned-byte-p 12 count)
                  (or (equal commit 0) (< count 2049)) (unsigned-byte-p 12 token)
                  (unsigned-byte-p 1 commit) (4vec-p tape))
             (equal (fq468-tape-slot-bits slot next)
                    (if (and (equal commit 1) (equal slot count)) token
                      (fq468-tape-slot-bits slot tape)))))
  :hints (("Goal" :cases ((equal commit 1))
           :use ((:instance fq468-head-tape-stv-evaluates-the-checked-expression
                            (env (fq468-head-tape-stimulus count commit token tape)))
                 fq468-tape-offset-and-unsigned-port-widths
                 fq468-head-tape-write-form-effect
                 (:instance fq468-tape-finite-packing-preserves-every-legal-slot
                            (tape (if (equal commit 1) (fq468-tape-install count token tape) tape))
                            (extra 0))
                 (:instance fq468-tape-word-install-updates-exactly-one-slot (address count)))
           :in-theory (disable svtv-run (:e fq468-head-tape-edge) (:e fq468-head-tape-write-form)
                               fq468-tape-svex-call-value fq468-tape-svex-variable-value
                               svex-eval svex-env-lookup fq468-head-tape-stimulus)
           :do-not-induct t))
  :rule-classes nil)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
 (local (include-book "arithmetic/top-with-meta" :dir :system))

 (local
  (defthm fq468-head-tape-selected-stv-result-evaluates-the-checked-expression
    (equal (svex-env-lookup 'next-tape
                            (svtv-run (fq468-head-tape-edge) env :include '(next-tape) :boolvars nil))
           (svex-eval (fq468-head-tape-write-form) env))
    :hints (("Goal" :use fq468-g50-compiled-tape-mux-installs-at-the-pre-edge-count
             :in-theory (e/d (svtv-run svex-lookup svex-lookup-of-fal-extract svex-lookup-of-cons)
                             ((:e fq468-head-tape-edge) (:e fq468-head-tape-write-form)
                              fq468-tape-svex-call-value fq468-tape-svex-variable-value
                              svex-eval svex-env-lookup svex-alist-eval acl2::fal-extract))
             :do-not-induct t))
    :rule-classes nil))

 (local
  (defthm fq468-head-tape-write-form-depends-only-on-its-bound-inputs
    (let ((count (svex-env-lookup 'count env))
          (commit (svex-env-lookup 'commit env))
          (token (svex-env-lookup 'token env))
          (tape (svex-env-lookup 'tape env)))
      (implies (and (equal (svex-env-lookup 'append env) 0)
                    (equal (svex-env-lookup 'append-c env) -1)
                    (equal (svex-env-lookup 'commit-c env) -1)
                    (equal (svex-env-lookup 'count-c env) -1)
                    (equal (svex-env-lookup 'token-c env) -1)
                    (equal (svex-env-lookup 'tape-c env) -1))
               (equal (svex-eval (fq468-head-tape-write-form) env)
                      (svex-eval (fq468-head-tape-write-form)
                                 (fq468-head-tape-stimulus count commit token tape)))))
    :hints (("Goal" :in-theory (e/d (fq468-head-tape-write-form fq468-head-tape-stimulus
                                     svexlist-eval svex-eval-of-quoted svex-env-lookup)
                                    (svex-apply 4vec-concat 4vec-?* 4vec-bit?!))
             :do-not-induct t))
    :rule-classes nil))

 (local
  (defthm fq468-head-tape-stv-holds-its-packing-without-admission
    (implies (and (equal (svex-env-lookup 'append-c env) -1)
                  (equal (svex-env-lookup 'commit-c env) -1)
                  (equal (svex-env-lookup 'tape-c env) -1)
                  (equal (svex-env-lookup 'append env) 0)
                  (equal (svex-env-lookup 'commit env) 0))
             (equal (svex-env-lookup 'next-tape
                                    (svtv-run (fq468-head-tape-edge) env :include '(next-tape) :boolvars nil))
                    (4vec-concat 24588 (svex-env-lookup 'tape env) 0)))
    :hints (("Goal" :use fq468-head-tape-selected-stv-result-evaluates-the-checked-expression
             :in-theory (e/d (fq468-head-tape-write-form svexlist-eval svex-eval-of-quoted svex-apply)
                            (svtv-run svex-env-lookup 4vec-concat 4vec-?* 4vec-bit?!))
             :do-not-induct t))
    :rule-classes nil))

 (local
  (defthm fq468-head-bound-tape-stv-updates-its-watched-word
    (let* ((next (svex-env-lookup 'next-tape
                                  (svtv-run (fq468-head-tape-edge) env :include '(next-tape) :boolvars nil)))
           (count (svex-env-lookup 'count env))
           (commit (svex-env-lookup 'commit env))
           (token (svex-env-lookup 'token env))
           (tape (svex-env-lookup 'tape env))
           (offset (* 12 (- 2048 slot))))
      (implies (and (natp slot) (< slot 2049) (unsigned-byte-p 12 count)
                    (or (equal commit 0) (< count 2049)) (unsigned-byte-p 12 token)
                    (unsigned-byte-p 1 commit)
                    (equal (svex-env-lookup 'append env) 0)
                    (equal (svex-env-lookup 'append-c env) -1)
                    (equal (svex-env-lookup 'commit-c env) -1)
                    (equal (svex-env-lookup 'count-c env) -1)
                    (equal (svex-env-lookup 'token-c env) -1)
                    (equal (svex-env-lookup 'tape-c env) -1))
               (equal (4vec-part-select offset 12 next)
                      (if (and (equal commit 1) (equal slot count)) token
                        (4vec-part-select offset 12 tape)))))
    :hints (("Goal"
             :use (fq468-head-tape-selected-stv-result-evaluates-the-checked-expression
                   fq468-head-tape-write-form-depends-only-on-its-bound-inputs
                   (:instance fq468-tape-offset-and-unsigned-port-widths
                              (count (svex-env-lookup 'count env))
                              (commit (svex-env-lookup 'commit env))
                              (token (svex-env-lookup 'token env)))
                   (:instance fq468-head-tape-write-form-effect
                              (count (svex-env-lookup 'count env))
                              (commit (svex-env-lookup 'commit env))
                              (token (svex-env-lookup 'token env))
                              (tape (svex-env-lookup 'tape env)))
                   (:instance fq468-tape-finite-packing-preserves-every-legal-slot
                              (tape (if (equal (svex-env-lookup 'commit env) 1)
                                        (fq468-tape-install (svex-env-lookup 'count env)
                                                            (svex-env-lookup 'token env)
                                                            (svex-env-lookup 'tape env))
                                      (svex-env-lookup 'tape env)))
                              (extra 0))
                   (:instance fq468-tape-word-install-updates-exactly-one-slot
                              (address (svex-env-lookup 'count env))
                              (token (svex-env-lookup 'token env))
                              (tape (svex-env-lookup 'tape env))))
             :in-theory (e/d (fq468-tape-slot-bits)
                             (svtv-run fq468-head-tape-stimulus 4vec-part-select
                              svex-eval svex-env-lookup fq468-tape-svex-call-value
                              fq468-tape-svex-variable-value))
             :do-not-induct t))))

 (def-svtv-data-export fq468-head-tape-edge-data)
 (make-event
  '(def-svtv-refinement fq468-head-tape-edge fq468-head-tape-edge-data
     :svtv-spec fq468-head-tape-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-head-tape-install-algebra
     :svtv fq468-head-tape-edge :svtv-spec fq468-head-tape-spec
     :input-vars () :spec-override-vars () :override-vars (count token)
     :override-var-bindings ((append 0) (commit 1) (tape (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil)
     :lemma-defthm defthm
     :lemma-args
     (:hints (("Goal"
               :use ((:instance fq468-head-bound-tape-stv-updates-its-watched-word
                                (slot count)
                                (env (list '(append-c . -1) '(commit-c . -1) '(tape-c . -1)
                                           '(count-c . -1) '(token-c . -1)
                                           '(append . 0) '(commit . 1) (cons 'tape (4vec hi lo))
                                           (cons 'count count) (cons 'token token)))))
               :in-theory (e/d (svex-env-lookup 4vec-p-when-integerp 4vec-fix)
                                                (svtv-run 4vec-part-select
                                                 fq468-head-bound-tape-stv-updates-its-watched-word))
               :do-not-induct t)))
     :unsigned-byte-hyps t :output-vars (next-tape)
     :output-parts ((4vec-part-select (* 12 (- 2048 count)) 12 next-tape))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (< count 2049) (unsigned-byte-p 24588 hi) (unsigned-byte-p 24588 lo))
     :concl (equal (4vec-part-select (* 12 (- 2048 count)) 12 next-tape) token)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-native-tape-commit-installs-the-token-at-the-pre-edge-count
     :svtv-spec-thmname fq468-head-tape-install-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-head-tape-watched-word-hold-algebra
     :svtv fq468-head-tape-edge :svtv-spec fq468-head-tape-spec
     :input-vars () :spec-override-vars () :override-vars (count commit token)
     :override-var-bindings ((append 0) (tape (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil)
     :lemma-defthm defthm
     :lemma-args
     (:hints (("Goal"
               :use ((:instance fq468-head-bound-tape-stv-updates-its-watched-word
                                (env (list '(append-c . -1) '(tape-c . -1) '(count-c . -1)
                                           '(commit-c . -1) '(token-c . -1) '(append . 0)
                                           (cons 'tape (4vec hi lo)) (cons 'count count)
                                           (cons 'commit commit) (cons 'token token)))))
               :in-theory (e/d (svex-env-lookup 4vec-p-when-integerp 4vec-fix)
                                                (svtv-run 4vec-part-select
                                                 fq468-head-bound-tape-stv-updates-its-watched-word))
               :do-not-induct t)))
     :unsigned-byte-hyps t :output-vars (next-tape)
     :output-parts ((4vec-part-select (* 12 (- 2048 slot)) 12 next-tape))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (natp slot) (< slot 2049)
               (unsigned-byte-p 24588 hi) (unsigned-byte-p 24588 lo)
               (or (equal commit 0) (< count 2049))
               (or (equal commit 0) (not (equal slot count)))
               (integerp (4vec-part-select (* 12 (- 2048 slot)) 12 (4vec hi lo))))
     :concl (equal (4vec-part-select (* 12 (- 2048 slot)) 12 next-tape)
                   (4vec-part-select (* 12 (- 2048 slot)) 12 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-native-tape-holds-the-unselected-watched-word
     :svtv-spec-thmname fq468-head-tape-watched-word-hold-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-head-tape-without-admission-algebra
     :svtv fq468-head-tape-edge :svtv-spec fq468-head-tape-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((append 0) (commit 0) (tape (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil)
     :lemma-defthm defthm
     :lemma-args
     (:hints (("Goal"
               :use ((:instance fq468-head-tape-stv-holds-its-packing-without-admission
                                (env (list '(append-c . -1) '(commit-c . -1) '(tape-c . -1)
                                           '(append . 0) '(commit . 0) (cons 'tape (4vec hi lo)))))
                     (:instance fq468-tape-finite-packing-preserves-every-legal-slot
                                (tape (4vec hi lo)) (extra 0)))
               :in-theory (e/d (svex-env-lookup fq468-tape-slot-bits 4vec-p-when-integerp 4vec-fix)
                              (svtv-run 4vec-part-select 4vec-concat))
               :do-not-induct t)))
     :unsigned-byte-hyps t :output-vars (next-tape)
     :output-parts ((4vec-part-select (* 12 (- 2048 slot)) 12 next-tape))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (natp slot) (< slot 2049)
               (unsigned-byte-p 24588 hi) (unsigned-byte-p 24588 lo)
               (integerp (4vec-part-select (* 12 (- 2048 slot)) 12 (4vec hi lo))))
     :concl (equal (4vec-part-select (* 12 (- 2048 slot)) 12 next-tape)
                   (4vec-part-select (* 12 (- 2048 slot)) 12 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-native-tape-holds-the-watched-word-without-admission
     :svtv-spec-thmname fq468-head-tape-without-admission-algebra
     :eliminate-override-vars :all :rule-classes nil)))
