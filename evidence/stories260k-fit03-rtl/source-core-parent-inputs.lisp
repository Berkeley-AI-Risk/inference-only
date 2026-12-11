(in-package "SV")
(include-book "source-core-live-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-core-parent-service-paths*
  '("clear" "clk" "cached" "length" "rst_n" "start" ("tape_ram" . "DO")))
(defconst *s03-core-parent-service-binders* '("clear" "clk" "cached" "length" "rst_n" "start" "tape_pin"))
(defconst *s03-core-parent-input-equations*
  '((concat 1 "clear" 0)
    (concat 1 "clk" 0)
    (concat 7 "cached" 0)
    (concat 7 (b- (concat 8 "length" 0) 1) 0)
    (concat 1 "rst_n" 0)
    (concat 1 "start" 0)
    (concat 9 "tape_pin" 0)))

(defund s03-checked-core-parent-input-bindings (sampled)
  (let ((table (s03-core-live-port-table sampled)))
    (pairlis$ *s03-core-parent-service-binders*
              (s03-lookup-equations (s03-output-keys *s03-core-parent-service-paths*) table))))

(defund s03-shared-core-parent-live-port-binding-p (sampled)
  (let* ((table (s03-core-live-port-table sampled))
         (sub (s03-checked-core-parent-input-bindings sampled))
         (bound (with-fast-alist sub (svexlist-rewrite-top (svexlist-subst *s03-core-parent-input-equations* sub))))
         (measured (s03-lookup-equations (s03-output-keys *s03-core-live-port-paths*) table)))
    (and (s03-known-measured-paths-p *s03-core-parent-service-paths* table)
         (s03-known-measured-paths-p *s03-core-live-port-paths* table)
         (equal (len (s03-lookup-equations (s03-output-keys *s03-core-parent-service-paths*) table))
                (len *s03-core-parent-service-binders*))
         (s03-check-normalized-closed-core-overlay bound measured))))

(local (defthmd s03-both-core-parent-input-tables-meet-the-exact-binding-check
  (and (s03-shared-core-parent-live-port-binding-p t)
       (s03-shared-core-parent-live-port-binding-p nil))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-shared-core-parent-live-port-binding-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-parent-input-bindings-denote-the-exact-observed-port-words
  (implies (s03-check-normalized-closed-core-overlay (svexlist-rewrite-top (svexlist-subst local sub)) measured)
    (equal (svexlist-eval measured env) (svexlist-eval local (svex-alist-eval sub env))))
  :hints (("Goal"
           :use ((:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                      (as (svexlist-rewrite-fixpoint (svexlist-rewrite-top (svexlist-subst local sub)) :count 3))
                      (bs (svexlist-rewrite-fixpoint measured :count 3)))
                 (:instance svexlist-rewrite-fixpoint-correct
                      (x (svexlist-rewrite-top (svexlist-subst local sub))) (count 3) (verbosep nil))
                 (:instance svexlist-rewrite-fixpoint-correct (x measured) (count 3) (verbosep nil)))
           :in-theory (union-theories '(s03-check-normalized-closed-core-overlay svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-both-actual-cores-take-their-nonweight-inputs-from-the-same-seven-service-probes
  (let* ((table (s03-core-live-port-table sampled))
         (measured (svex-alist-eval table env)))
    (implies (booleanp sampled)
      (equal (s03-measured-paths *s03-core-live-port-paths* measured)
             (svexlist-eval *s03-core-parent-input-equations*
               (pairlis$ *s03-core-parent-service-binders* (s03-measured-paths *s03-core-parent-service-paths* measured))))))
  :hints (("Goal"
           :cases ((equal sampled t))
           :use (s03-both-core-parent-input-tables-meet-the-exact-binding-check
                 (:instance s03-measured-paths-denote
                            (paths *s03-core-live-port-paths*) (equations (s03-core-live-port-table sampled)))
                 (:instance s03-measured-paths-denote
                            (paths *s03-core-parent-service-paths*) (equations (s03-core-live-port-table sampled)))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-core-parent-service-binders*)
                            (vals (s03-lookup-equations (s03-output-keys *s03-core-parent-service-paths*)
                                                       (s03-core-live-port-table sampled))))
                 (:instance s03-the-checked-parent-input-bindings-denote-the-exact-observed-port-words
                            (local *s03-core-parent-input-equations*) (sub (s03-checked-core-parent-input-bindings sampled))
                            (measured (s03-lookup-equations (s03-output-keys *s03-core-live-port-paths*)
                                                            (s03-core-live-port-table sampled)))))
           :in-theory (union-theories '(s03-shared-core-parent-live-port-binding-p s03-checked-core-parent-input-bindings
                                        booleanp (:e len) (:e svarlist-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
