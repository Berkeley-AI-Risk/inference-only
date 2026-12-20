(in-package "SV")

(include-book "shell-tape-indexed-read-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-tape-indexed-append-expression ()
  (let* ((unknown '(-1 . 0))
         (xtoken '(4095 . 0))
         (phase '(concat 5 (bit?! phase-test phase (31 . 0)) 0))
         (count '(concat 12 (bit?! count-test count (4095 . 0)) 0))
         (old (list 'bit?! 'tape-test 'tape (cons (1- (expt 2 24588)) 0)))
         (offset (list '* 12 (list 'b- 2048 count)))
         (idle (list '== phase 0))
         (idle-gates
          (list 'bitand
                (list 'bitand (list 'bitand (list 'bitand (list 'bitand idle unknown) unknown)
                                                 unknown) unknown)
                unknown))
         (admit (list 'bitand unknown (list 'bitand (list 'bitand idle-gates (list '< count 2048)) '(1 . 0))))
         (commit
          (list 'bitand (list 'bitand (list 'bitand (list '== phase 21) '(1 . 0)) unknown)
                (list '< count 2049)))
         (append-test (list 'concat 1 (list 'bit?! 'append-test 'append admit) 0))
         (commit-test (list 'concat 1 (list 'bit?! 'commit-test 'commit commit) 0))
         (token (list 'bit?! 'token-test 'token xtoken)))
    (list 'concat 24588
          (list '?* append-test (list 'partinst offset 12 old token)
                (list '?* commit-test (list 'partinst offset 12 old xtoken) old))
          0)))

(defthm fq468-g50-compiled-tape-append-selects-the-pre-edge-tape-count
  (equal (svex-lookup 'next-tape (svtv->outexprs (fq468-first-tape-edge)))
         (fq468-tape-indexed-append-expression))
  :hints (("Goal" :in-theory (enable (:e fq468-first-tape-edge) (:e fq468-tape-indexed-append-expression)
                                    (:e svtv->outexprs) (:e svex-lookup))))
  :rule-classes nil)

(local (defthm fq468-append-svex-call-value
  (implies (and (symbolp fn) fn (not (member-eq fn '(quote :var t))))
           (equal (svex-eval (cons fn args) env)
                  (svex-apply fn (svexlist-eval args env))))
  :hints (("Goal" :expand ((svex-eval (cons fn args) env))
           :in-theory (enable svex-kind svex-call->fn svex-call->args fnsym-fix)))))

(local (defthm fq468-append-svex-variable-value
  (implies (and (symbolp key) key (not (eq key t)))
           (equal (svex-eval key env) (svex-env-lookup key env)))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-var->name)))))

(local (defthm fq468-append-bound-controls-select-the-append-branch
  (and (equal (4vec-bit?! -1 x y) (4vec-fix x))
       (equal (4vec-?* 1 x y) (4vec-fix x)))
  :hints (("Goal" :in-theory (enable 4vec-bit?! 4vec-bitmux logite 4vec-?* 3vec-?*)))))

(local (defthm fq468-append-defined-count-and-token-have-their-port-widths
  (implies (and (unsigned-byte-p 12 count) (unsigned-byte-p 12 token))
           (and (equal (4vec-concat 12 count 0) count)
                (equal (4vec-times 12 (4vec-minus 2048 count)) (* 12 (- 2048 count)))
                (equal (4vec-zero-ext 12 token) token)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-times 4vec-minus 4vec-zero-ext
                                    2vec-p 2vec->val 2vec 4vec 4vec->upper 4vec->lower)))))

(local (defthm fq468-append-svtv-evaluates-the-checked-expression
  (equal (svex-env-lookup 'next-tape
                          (svtv-run (fq468-first-tape-edge) env :include '(next-tape) :boolvars nil))
         (svex-eval (fq468-tape-indexed-append-expression) env))
  :hints (("Goal" :use fq468-g50-compiled-tape-append-selects-the-pre-edge-tape-count
           :in-theory (e/d (svtv-run svex-lookup svex-lookup-of-fal-extract svex-lookup-of-cons)
                           ((:e fq468-first-tape-edge) (:e fq468-tape-indexed-append-expression)
                            fq468-append-svex-call-value fq468-append-svex-variable-value
                            svex-eval svex-env-lookup svex-alist-eval acl2::fal-extract))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-append-svtv-installs-the-word-at-the-pre-edge-count
  (let ((count (svex-env-lookup 'count env))
        (token (svex-env-lookup 'token env))
        (tape (svex-env-lookup 'tape env)))
    (implies (and (unsigned-byte-p 12 count) (unsigned-byte-p 12 token)
                  (equal (svex-env-lookup 'append env) 1)
                  (equal (svex-env-lookup 'append-test env) -1)
                  (equal (svex-env-lookup 'count-test env) -1)
                  (equal (svex-env-lookup 'token-test env) -1)
                  (equal (svex-env-lookup 'tape-test env) -1))
             (equal (svex-env-lookup 'next-tape
                                     (svtv-run (fq468-first-tape-edge) env :include '(next-tape) :boolvars nil))
                    (4vec-concat 24588 (fq468-tape-install count token tape) 0))))
  :hints (("Goal"
           :use fq468-append-svtv-evaluates-the-checked-expression
           :in-theory (e/d (fq468-tape-indexed-append-expression fq468-tape-install svexlist-eval
                            svex-eval-of-quoted svex-apply)
                           (svtv-run svex-env-lookup 4vec-part-install 4vec-concat 4vec-bit?! 4vec-?*
                            4vec-times 4vec-minus))
           :do-not-induct t))
  :rule-classes nil))

(defmacro fq468-define-append-slot-effect (algebra event slot hyp value)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-first-tape-edge :svtv-spec fq468-first-tape-spec
         :input-vars () :spec-override-vars () :override-vars (count token)
         :override-var-bindings ((append 1) (tape (4vec hi lo)))
         :lemma-svtv-run-args (:boolvars nil)
         :lemma-defthm defthm
         :lemma-args
         (:hints (("Goal"
                   :use ((:instance fq468-append-svtv-installs-the-word-at-the-pre-edge-count
                            (env (list '(append-test . -1) '(tape-test . -1)
                                       '(count-test . -1) '(token-test . -1)
                                       '(append . 1) (cons 'tape (4vec hi lo))
                                       (cons 'count count) (cons 'token token))))
                         (:instance fq468-tape-finite-packing-preserves-every-legal-slot
                           (slot ,slot) (tape (fq468-tape-install count token (4vec hi lo))) (extra 0))
                         (:instance fq468-tape-word-install-updates-exactly-one-slot
                           (slot ,slot) (address count) (tape (4vec hi lo))))
                   :in-theory (e/d (svex-env-lookup fq468-tape-slot-bits 4vec-p-when-integerp 4vec-fix)
                                   (svtv-run 4vec-part-select 4vec-concat 4vec-zero-ext))
                   :do-not-induct t)))
         :unsigned-byte-hyps t :output-vars (next-tape)
         :output-parts ((4vec-part-select (* 12 (- 2048 ,slot)) 12 next-tape))
         :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
         :hyp (and (< count 2048) (unsigned-byte-p 24588 hi) (unsigned-byte-p 24588 lo) ,hyp)
         :concl (equal (4vec-part-select (* 12 (- 2048 ,slot)) 12 next-tape) ,value)))
     (make-event
      '(def-svtv-to-fsm-thm ,event
         :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(fq468-define-append-slot-effect
 fq468-appended-tape-slot-algebra
 fq468-g50-accepted-append-installs-the-word-at-the-actual-tape-count
 count t token)

(fq468-define-append-slot-effect
 fq468-append-keeps-another-tape-slot-algebra
 fq468-g50-accepted-append-preserves-every-other-defined-tape-word
 slot
 (and (natp slot) (< slot 2049) (not (equal slot count))
      (integerp (4vec-part-select (* 12 (- 2048 slot)) 12 (4vec hi lo))))
 (4vec-part-select (* 12 (- 2048 slot)) 12 (4vec hi lo)))
