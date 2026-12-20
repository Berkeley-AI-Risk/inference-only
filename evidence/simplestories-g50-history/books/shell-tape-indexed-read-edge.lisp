(in-package "SV")

(include-book "first-tape-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-tape-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-tape-indexed-read-expression ()
  (let* ((unknown '(-1 . 0))
         (phase '(concat 5 (bit?! phase-test phase (31 . 0)) 0))
         (position '(concat 12 (bit?! position-test position (4095 . 0)) 0))
         (tape (list 'concat 24588
                     (list 'bit?! 'tape-test 'tape (cons (1- (expt 2 24588)) 0))
                     unknown))
         (select (list 'partsel (list '* 12 (list 'b- 2048 position)) 12 tape)))
    (list 'concat 12 (list '?* (list 'concat 1 (list '== phase 1) 0) select unknown) 0)))

(defthm fq468-g50-compiled-tape-read-selects-the-replay-position
  (equal (svex-lookup 'read-token (svtv->outexprs (fq468-first-tape-edge)))
         (fq468-tape-indexed-read-expression))
  :hints (("Goal" :in-theory (enable (:e fq468-first-tape-edge) (:e fq468-tape-indexed-read-expression)
                                    (:e svtv->outexprs) (:e svex-lookup))))
  :rule-classes nil)

(local (defthm fq468-tape-read-svex-call-value
  (implies (and (symbolp fn) fn (not (member-eq fn '(quote :var t))))
           (equal (svex-eval (cons fn args) env)
                  (svex-apply fn (svexlist-eval args env))))
  :hints (("Goal" :expand ((svex-eval (cons fn args) env))
           :in-theory (enable svex-kind svex-call->fn svex-call->args fnsym-fix)))))

(local (defthm fq468-tape-read-svex-variable-value
  (implies (and (symbolp key) key (not (eq key t)))
           (equal (svex-eval key env) (svex-env-lookup key env)))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-var->name)))))

(local (defthm fq468-tape-sampled-select-rewrites-the-guarded-expression
  (equal (svex-env-lookup 'read-token
                          (svtv-run (fq468-first-tape-edge) env :include '(read-token) :boolvars nil))
         (svex-eval (fq468-tape-indexed-read-expression) env))
  :hints (("Goal" :use fq468-g50-compiled-tape-read-selects-the-replay-position
           :in-theory (e/d (svtv-run svex-lookup svex-lookup-of-fal-extract svex-lookup-of-cons)
                           ((:e fq468-first-tape-edge) (:e fq468-tape-indexed-read-expression)
                            fq468-tape-read-svex-call-value fq468-tape-read-svex-variable-value
                            svex-eval svex-env-lookup svex-alist-eval acl2::fal-extract))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tape-read-selected-word-is-12-bits-if-defined
  (implies (integerp (4vec-part-select offset 12 tape))
           (unsigned-byte-p 12 (4vec-part-select offset 12 tape)))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat
                                    4vec 4vec->lower 4vec->upper)))))

(local (defthm fq468-tape-read-selects-the-bound-branches
  (and (equal (4vec-bit?! -1 x y) (4vec-fix x))
       (equal (4vec-?* 1 x y) (4vec-fix x)))
  :hints (("Goal" :in-theory (enable 4vec-bit?! 4vec-bitmux logite 4vec-?* 3vec-?*)))))

(local (defthm fq468-tape-read-zero-pads-a-defined-word-without-change
  (implies (and (natp width) (unsigned-byte-p width x))
           (equal (4vec-concat width x 0) x))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec 4vec->upper 4vec->lower)))))

(local (defthm fq468-tape-indexed-select-has-the-known-source-word
  (let* ((position (svex-env-lookup 'position env))
         (tape (svex-env-lookup 'tape env))
         (word (fq468-tape-slot-bits position tape)))
    (implies (and (unsigned-byte-p 12 position) (< position 2049) (integerp word)
                  (equal (svex-env-lookup 'phase env) 1)
                  (equal (svex-env-lookup 'phase-test env) -1)
                  (equal (svex-env-lookup 'position-test env) -1)
                  (equal (svex-env-lookup 'tape-test env) -1))
             (equal (svex-env-lookup 'read-token
                                     (svtv-run (fq468-first-tape-edge) env :include '(read-token) :boolvars nil))
                    word)))
  :hints (("Goal"
           :use (fq468-tape-sampled-select-rewrites-the-guarded-expression
                 (:instance fq468-tape-finite-packing-preserves-every-legal-slot
                   (slot (svex-env-lookup 'position env)) (tape (svex-env-lookup 'tape env)) (extra '(-1 . 0)))
                 (:instance fq468-tape-read-selected-word-is-12-bits-if-defined
                   (offset (* 12 (- 2048 (svex-env-lookup 'position env)))) (tape (svex-env-lookup 'tape env))))
           :in-theory (e/d (fq468-tape-indexed-read-expression fq468-tape-slot-bits svexlist-eval
                            svex-eval-of-quoted svex-apply 4vec-times 4vec-minus 4vec-==
                            2vec-p 2vec->val 2vec 4vec 4vec->upper 4vec->lower)
                           (svtv-run svex-env-lookup 4vec-part-select 4vec-zero-ext loghead
                            4vec-bit?! 4vec-?* 4vec-concat))
           :do-not-induct t))
  :rule-classes nil))

(make-event
 '(def-svtv-generalized-thm fq468-replayed-tape-slot-algebra
    :svtv fq468-first-tape-edge :svtv-spec fq468-first-tape-spec
    :input-vars () :spec-override-vars () :override-vars (position)
    :override-var-bindings ((phase 1) (tape (4vec hi lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :lemma-defthm defthm
    :lemma-args
    (:hints (("Goal"
              :use ((:instance fq468-tape-indexed-select-has-the-known-source-word
                       (env (list '(phase-test . -1) '(tape-test . -1) '(position-test . -1)
                                  '(phase . 1) (cons 'tape (4vec hi lo)) (cons 'position position)))))
              :in-theory (e/d (svex-env-lookup 4vec-p-when-integerp 4vec-fix) (svtv-run 4vec-part-select))
              :do-not-induct t)))
    :unsigned-byte-hyps t
    :output-vars (read-token)
    :hyp (and (< position 2049) (unsigned-byte-p 24588 hi) (unsigned-byte-p 24588 lo)
              (integerp (fq468-tape-slot-bits position (4vec hi lo))))
    :concl (equal read-token (fq468-tape-slot-bits position (4vec hi lo)))))

(make-event
 '(def-svtv-to-fsm-thm fq468-g50-replay-loads-the-word-at-the-actual-tape-position
    :svtv-spec-thmname fq468-replayed-tape-slot-algebra
    :eliminate-override-vars :all :rule-classes nil))
