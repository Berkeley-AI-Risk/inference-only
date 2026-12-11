(in-package "SV")
(include-book "source-core-physical-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-observed-core-live-keys* '("cancel" "clk" "first_pos" "last_pos" "rst_n" "start" "tape_data"))
(defconst *s03-core-live-port-paths*
  '(("core" . "cancel") "clk" ("core" . "first_pos") ("core" . "last_pos")
    ("core" . "rst_n") ("core" . "start") ("core" . "tape_data")))

(defund s03-core-live-port-table (sampled)
  (if sampled *s03-work-probe-equations* (s260-instrumented-ports)))

(defund s03-core-live-port-aliases (sampled)
  (svex-alist-extract *s03-observed-core-live-keys* (nth 4 (s03-closed-core-overlay sampled))))

(defund s03-core-live-weight-binding (sampled)
  (svex-alist-extract '("weight_rom") (nth 4 (s03-closed-core-overlay sampled))))

(defund s03-core-live-port-binding-checked-p (sampled)
  (let* ((table (s03-core-live-port-table sampled))
         (aliases (s03-core-live-port-aliases sampled))
         (measured (s03-lookup-equations (s03-output-keys *s03-core-live-port-paths*) table)))
    (and (s03-known-measured-paths-p *s03-core-live-port-paths* table)
         (equal (len measured) 7)
         (equal aliases (pairlis$ *s03-observed-core-live-keys* measured)))))

(local (defthmd s03-the-seven-live-nonweight-inputs-use-the-actual-existing-observer-expressions
  (and (s03-core-live-port-binding-checked-p t) (s03-core-live-port-binding-checked-p nil))
  :hints (("Goal" :in-theory (union-theories '((:e s03-core-live-port-binding-checked-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-both-bound-live-weight-expressions-are-the-same-fixed-configuration-input
  (and (equal (s03-core-live-weight-binding t) (s03-core-live-weight-binding nil))
       (equal (svex-alist-vars (s03-core-live-weight-binding t)) (list (make-svar :name '("core" . "weight_rom")))))
  :hints (("Goal" :in-theory (union-theories '((:e s03-core-live-weight-binding) (:e svex-alist-vars) (:e svar))
                                            (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-bound-live-core-ports-expose-the-measured-actual-seven-nonweight-inputs
  (implies (booleanp sampled)
    (equal (svex-env-extract *s03-observed-core-live-keys* (s03-standalone-core-entering-environment sampled env))
           (pairlis$ *s03-observed-core-live-keys*
             (s03-measured-paths *s03-core-live-port-paths* (svex-alist-eval (s03-core-live-port-table sampled) env)))))
  :hints (("Goal"
           :cases ((equal sampled t))
           :use (s03-the-seven-live-nonweight-inputs-use-the-actual-existing-observer-expressions
                 (:instance s03-measured-paths-denote (paths *s03-core-live-port-paths*)
                            (equations (s03-core-live-port-table sampled)))
                 (:instance svex-alist-eval-of-svex-alist-extract
                            (keys *s03-observed-core-live-keys*) (alist (nth 4 (s03-closed-core-overlay sampled))))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-observed-core-live-keys*)
                            (vals (s03-lookup-equations (s03-output-keys *s03-core-live-port-paths*)
                                                       (s03-core-live-port-table sampled)))))
           :in-theory (union-theories '(s03-core-live-port-binding-checked-p s03-core-live-port-aliases
                                        s03-standalone-core-entering-environment booleanp
                                        (:e svarlist-p) (:e len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-bound-live-weight-rom-agrees-whenever-the-configured-rom-word-agrees
  (implies (equal (svex-env-lookup (make-svar :name '("core" . "weight_rom")) sampled-env)
                  (svex-env-lookup (make-svar :name '("core" . "weight_rom")) greedy-env))
    (equal (svex-env-extract '("weight_rom") (s03-standalone-core-entering-environment t sampled-env))
           (svex-env-extract '("weight_rom") (s03-standalone-core-entering-environment nil greedy-env))))
  :hints (("Goal"
           :use (s03-both-bound-live-weight-expressions-are-the-same-fixed-configuration-input
                 (:instance svex-alist-eval-when-envs-agree
                            (x (s03-core-live-weight-binding t)) (env1 sampled-env) (env2 greedy-env))
                 (:instance svex-alist-eval-of-svex-alist-extract
                            (keys '("weight_rom")) (alist (nth 4 (s03-closed-core-overlay t))) (env sampled-env))
                 (:instance svex-alist-eval-of-svex-alist-extract
                            (keys '("weight_rom")) (alist (nth 4 (s03-closed-core-overlay nil))) (env greedy-env)))
           :in-theory (union-theories '(s03-standalone-core-entering-environment s03-core-live-weight-binding
                                        svex-envs-agree (:e endp) (:e consp) (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-the-seven-projected-port-words-and-one-weight-word-cover-the-live-core-inputs
  (implies (and (equal (svex-env-extract *s03-observed-core-live-keys* a)
                       (svex-env-extract *s03-observed-core-live-keys* b))
                (equal (svex-env-extract '("weight_rom") a) (svex-env-extract '("weight_rom") b)))
    (svex-envs-agree *s03-standalone-core-live-input-keys* a b))
  :hints (("Goal" :in-theory (e/d (svex-env-extract svex-envs-agree)
                                 (svex-env-lookup svex-env-fix))))))

(defthm stories260k-fit03-matching-measured-live-ports-and-weight-rom-bind-the-same-eight-core-inputs
  (implies (and (equal (s03-measured-paths *s03-core-live-port-paths* (svex-alist-eval (s03-core-live-port-table t) sampled-env))
                       (s03-measured-paths *s03-core-live-port-paths* (svex-alist-eval (s03-core-live-port-table nil) greedy-env)))
                (equal (svex-env-lookup (make-svar :name '("core" . "weight_rom")) sampled-env)
                       (svex-env-lookup (make-svar :name '("core" . "weight_rom")) greedy-env)))
    (svex-envs-agree *s03-standalone-core-live-input-keys*
                    (s03-standalone-core-entering-environment t sampled-env)
                    (s03-standalone-core-entering-environment nil greedy-env)))
  :hints (("Goal"
           :use (stories260k-fit03-the-bound-live-weight-rom-agrees-whenever-the-configured-rom-word-agrees
                 (:instance stories260k-fit03-the-bound-live-core-ports-expose-the-measured-actual-seven-nonweight-inputs
                            (sampled t) (env sampled-env))
                 (:instance stories260k-fit03-the-bound-live-core-ports-expose-the-measured-actual-seven-nonweight-inputs
                            (sampled nil) (env greedy-env))
                 (:instance s03-the-seven-projected-port-words-and-one-weight-word-cover-the-live-core-inputs
                            (a (s03-standalone-core-entering-environment t sampled-env))
                            (b (s03-standalone-core-entering-environment nil greedy-env))))
           :in-theory (union-theories '(booleanp) (theory 'minimal-theory))))
  :rule-classes nil)
