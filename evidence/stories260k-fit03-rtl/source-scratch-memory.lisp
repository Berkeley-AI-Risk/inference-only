(in-package "SV")
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-words" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-source-scratch-next-table () (car *s03-machine*))
(defund s03-source-scratch-probe-table () *s03-work-probe-equations*)

(local (defund s03-scratch-work-edge (env)
  (let ((rising (s03-engine-rising-env env))
        (table (s03-source-scratch-probe-table)))
    (mv (svex-alist-eval (s03-source-scratch-next-table) rising)
        (svex-alist-eval table (acons "clk" 0 env))
        (svex-alist-eval table rising)))))

(local (defthmd s03-the-scratch-clock-is-the-configured-work-edge
  (equal (s03-scratch-work-edge env) (s03-work-edge env))
  :hints (("Goal"
           :in-theory (union-theories '(s03-scratch-work-edge s03-work-edge
                                        (:e s03-source-scratch-probe-table) (:e s03-source-scratch-next-table))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-fit03-scratch-banks-have-the-compiled-read-write-cuts
  (s260-check-array-banks *s260-local-arrays* (s03-source-scratch-next-table) (s03-source-scratch-probe-table))
  :hints (("Goal" :in-theory (union-theories '((:e s260-check-array-banks) (:e s03-source-scratch-next-table)
                                             (:e s03-source-scratch-probe-table))
                                             (theory 'minimal-theory)))))

(defund s03-source-array-low-saves (env)
  (svex-alist-eval (s03-source-scratch-next-table) (acons "clk" 0 env)))

(local (defthmd s03-source-array-low-pin-is-installed
  (s260-binding-agrees-p '(("clk" . 0)) (acons "clk" 0 env))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p svex-env-lookup svex-env-fix)))))

(local (defthmd s03-exact-source-clock-records-the-previous-low-level
  (equal (svex-env-lookup *s260-clock-past* (s03-source-array-low-saves env)) 0)
  :hints (("Goal"
           :use (s03-source-array-low-pin-is-installed
                 (:instance s260-checked-port-denotes
                            (key *s260-clock-past*) (expected 0) (equations (s03-source-scratch-next-table))
                            (bindings '(("clk" . 0))) (env (acons "clk" 0 env))))
           :in-theory (union-theories '(s03-source-array-low-saves (:e s260-checked-port-p) (:e s03-source-scratch-next-table))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-scratch-lookup-ignores-the-appended-state-for-a-saved-key
  (implies (svex-env-boundp key first)
    (equal (svex-env-lookup key (append first second)) (svex-env-lookup key first)))
  :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-boundp acl2::hons-assoc-equal-append)))))

(local (defthmd s03-scratch-lookup-in-a-pin-prefixed-environment
  (equal (svex-env-lookup key (cons (cons name value) env))
         (if (and (svar-p name) (equal (svar-fix key) name))
             (4vec-fix value)
           (svex-env-lookup key env)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local (defthmd s03-source-array-rising-environment-installs-the-sampled-low-state
  (equal (s03-engine-rising-env env)
         (acons "clk" 1 (append (s03-source-array-low-saves env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-engine-rising-env s03-source-array-low-saves (:e s03-source-scratch-next-table))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-scratch-low-state-binds-declared-keys
  (implies (svex-lookup key (s03-source-scratch-next-table))
    (svex-env-boundp key (s03-source-array-low-saves env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-source-array-low-saves svex-env-boundp-of-svex-alist-eval)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-scratch-saved-clock-is-a-declared-delay-key
  (svex-lookup *s260-clock-past* (s03-source-scratch-next-table))
  :hints (("Goal" :in-theory (union-theories '((:e s03-source-scratch-next-table) (:e svex-lookup))
                                           (theory 'minimal-theory))))))

(local (defthmd s03-source-array-rising-pins-are-installed
  (s260-binding-agrees-p (s260-array-high-pins) (s03-engine-rising-env env))
  :hints (("Goal"
           :use (s03-exact-source-clock-records-the-previous-low-level
                 s03-the-scratch-saved-clock-is-a-declared-delay-key)
           :in-theory (e/d (s260-array-high-pins s260-binding-agrees-p
                            s03-source-array-rising-environment-installs-the-sampled-low-state
                            s03-scratch-low-state-binds-declared-keys
                            s03-scratch-lookup-in-a-pin-prefixed-environment s03-scratch-lookup-ignores-the-appended-state-for-a-saved-key)
                           (s03-source-array-low-saves s03-engine-rising-env svex-env-lookup svex-alist-eval))))))

(local (defthmd s03-source-scratch-port-delays-keep-the-sampled-values
  (implies (and (s260-key-list-known keys (s03-source-scratch-next-table)) (s260-state-key-listp keys))
    (equal (s260-key-values keys (s03-engine-rising-env env))
           (s260-key-values keys (s03-source-array-low-saves env))))
  :hints (("Goal" :induct (s260-key-values keys env)
           :in-theory (e/d (s260-key-list-known s260-state-key-listp s260-state-keyp s260-key-values
                            s03-source-array-rising-environment-installs-the-sampled-low-state
                            s03-scratch-low-state-binds-declared-keys s03-scratch-lookup-in-a-pin-prefixed-environment
                            s03-scratch-lookup-ignores-the-appended-state-for-a-saved-key)
                           (s03-source-array-low-saves s03-engine-rising-env svex-env-lookup svex-alist-eval))))))

(local (defthmd s03-the-checked-scratch-fields-follow-the-actual-low-observations
  (implies (and (not (equal (svar-fix mem) "clk"))
                (s260-array-low-observations-okp mem keys ports width depth
                                                (s03-source-scratch-next-table) (s03-source-scratch-probe-table)))
    (let ((pre (mv-nth 1 (s03-scratch-work-edge env))) (saved (s03-source-array-low-saves env)))
      (and (equal (svex-env-lookup mem saved)
                  (4vec-concat (* (nfix width) (nfix depth)) (svex-env-lookup mem env) 0))
           (equal (s260-key-values keys saved) (s260-port-values ports pre)))))
  :hints (("Goal"
           :use (s03-source-array-low-pin-is-installed
                 (:instance s260-matching-specialization-denotes
                            (target (list (svex-call 'concat
                                             (list (svex-quote (* (nfix width) (nfix depth))) (svex-var mem) 0))))
                            (xs (list (svex-lookup mem (s03-source-scratch-next-table))))
                            (pins '(("clk" . 0))) (env (acons "clk" 0 env)))
                 (:instance s260-identical-register-words-denote
                            (env (acons "clk" 0 env))
                            (xs (s260-specialize-expressions (s260-key-rhses keys (s03-source-scratch-next-table)) '(("clk" . 0))))
                            (ys (s260-specialize-expressions
                                 (s260-port-rhses ports (s03-source-scratch-probe-table)) '(("clk" . 0))))))
           :in-theory (union-theories '(s260-array-low-observations-okp hons-equal s03-scratch-work-edge s03-source-array-low-saves
                                       s260-specialized-expressions-denote s260-key-rhses-denote s260-projected-expressions-denote
                                       svexlist-eval-of-cons svexlist-eval-nil s260-evaluate-array-concat s260-literal-ram-value
                                       s260-integer-expression-denotes (:e integerp) (:e svex-eval) (:t nfix)
                                       4vec-fix-of-4vec 4vec-p-when-integerp s260-memory-variable-evaluates
                                       svex-env-lookup-of-svex-alist-eval s03-scratch-lookup-in-a-pin-prefixed-environment
                                       s260-equal-conses mv-nth (:e zp) acons car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-scratch-rising-equations-read-the-sampled-low-words
  (implies (and (s260-array-high-update-okp mem q keys width depth abits
                                           (s03-source-scratch-next-table) (s03-source-scratch-probe-table))
                (s260-key-list-known keys (s03-source-scratch-next-table)))
    (b* (((mv next & post) (s03-scratch-work-edge env)))
      (equal (list (svex-env-lookup mem next) (svex-env-lookup q post))
             (s260-evaluate-array-inputs width depth abits
                                        (s260-key-values keys (s03-source-array-low-saves env))))))
  :hints (("Goal"
           :use (s03-source-array-rising-pins-are-installed
                 s03-source-scratch-port-delays-keep-the-sampled-values
                 (:instance s260-matching-specialization-denotes
                            (target (s260-array-template width depth abits (s260-formal-port-vars keys)))
                            (xs (list (svex-lookup mem (s03-source-scratch-next-table)) (svex-lookup q (s03-source-scratch-probe-table))))
                            (pins (s260-array-high-pins)) (env (s03-engine-rising-env env))))
           :in-theory (union-theories '(s260-array-high-update-okp hons-equal s03-scratch-work-edge
                                        s260-seven-array-inputs-denote s260-formal-keys-denote
                                        svexlist-eval-of-cons svexlist-eval-nil svex-env-lookup-of-svex-alist-eval
                                        mv-nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defund s03-scratch-saved-keys (name)
  (s260-delayed-vars (s260-array-fields name)))

(local (defthmd s03-the-head-of-a-sampled-key-list-reads-the-saved-word
  (equal (s260-key-values (cons key rest) env)
         (cons (svex-env-lookup key env) (s260-key-values rest env)))
  :hints (("Goal" :in-theory (enable s260-key-values)))))

(local (defthmd s03-all-checked-scratch-delays-are-declared-in-the-source-state
  (implies (member-equal row *s260-local-arrays*)
    (and (s260-key-list-known (s03-scratch-saved-keys (car row)) (s03-source-scratch-next-table))
         (not (equal (svar-fix (s260-array-memory-key (car row))) "clk"))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e s260-key-list-known) (:e s03-scratch-saved-keys)
                                       (:e s260-array-memory-key) (:e s03-source-scratch-next-table) (:e svar-fix) (:e car) (:e equal))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-all-fourteen-physical-scratch-arrays-follow-the-observed-read-and-write-ports
  (implies (member-equal row *s260-local-arrays*)
    (b* (((list name width depth abits) row)
         (mem (s260-array-memory-key name))
         (q (s260-array-q-key name))
         ((mv next pre post) (s03-work-edge env))
         (before (4vec-concat (* (nfix width) (nfix depth)) (svex-env-lookup mem env) 0)))
      (equal (list (svex-env-lookup mem next) (svex-env-lookup q post))
             (s260-evaluate-array-inputs width depth abits
                (cons before (s260-port-values (s260-array-port-paths name) pre))))))
  :hints (("Goal"
           :use (s03-the-fit03-scratch-banks-have-the-compiled-read-write-cuts
                 s03-all-checked-scratch-delays-are-declared-in-the-source-state
                 (:instance s260-checked-array-bank-member
                            (rows *s260-local-arrays*) (next (s03-source-scratch-next-table)) (table (s03-source-scratch-probe-table)))
                 (:instance s03-the-checked-scratch-fields-follow-the-actual-low-observations
                            (mem (s260-array-memory-key (car row))) (keys (cdr (s03-scratch-saved-keys (car row))))
                            (ports (s260-array-port-paths (car row))) (width (cadr row)) (depth (caddr row)))
                 (:instance s03-the-checked-scratch-rising-equations-read-the-sampled-low-words
                            (mem (s260-array-memory-key (car row))) (q (s260-array-q-key (car row)))
                            (keys (s03-scratch-saved-keys (car row))) (width (cadr row)) (depth (caddr row))
                            (abits (cadddr row))))
           :in-theory (union-theories '(s260-array-bank-okay s260-array-memory-key s260-array-q-key
                                        s260-array-port-paths s03-scratch-saved-keys s260-array-fields s260-delayed-vars
                                        s03-the-head-of-a-sampled-key-list-reads-the-saved-word
                                        s03-the-scratch-clock-is-the-configured-work-edge
                                        car-cons cdr-cons endp (:e consp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
  (b* (((list name w depth abits) row)
       (key (s260-array-memory-key name))
       ((mv next pre post) (s03-work-edge env))
       ((list q re ra we wa data) (s260-port-values (s260-array-port-paths name) pre))
       (before (svex-env-lookup key env))
       (after (svex-env-lookup key next))
       (output (svex-env-lookup (s260-array-q-key name) post)))
    (implies (and (member-equal row *s260-local-arrays*) (bitp re) (bitp we) (natp probe) (< probe depth)
                  (implies (equal re 1) (and (unsigned-byte-p abits ra) (< ra depth)))
                  (implies (equal we 1) (and (unsigned-byte-p abits wa) (< wa depth))))
      (and (equal (s260-memory-word w depth probe after)
                  (if (and (equal we 1) (equal probe wa)) (4vec-zero-ext w data)
                    (s260-memory-word w depth probe before)))
           (equal output (if (equal re 1) (s260-memory-word w depth ra before) (4vec-zero-ext w q))))))
  :hints (("Goal"
           :use (s260-approved-scratch-geometry
                 stories260k-fit03-all-fourteen-physical-scratch-arrays-follow-the-observed-read-and-write-ports
                 (:instance s260-observed-array-word-inference
                            (w (cadr row)) (depth (caddr row)) (abits (cadddr row))
                            (ports (s260-port-values (s260-array-port-paths (car row)) (mv-nth 1 (s03-work-edge env))))
                            (memory (svex-env-lookup (s260-array-memory-key (car row)) env))
                            (after (svex-env-lookup (s260-array-memory-key (car row)) (mv-nth 0 (s03-work-edge env))))
                            (result (svex-env-lookup (s260-array-q-key (car row)) (mv-nth 2 (s03-work-edge env))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
