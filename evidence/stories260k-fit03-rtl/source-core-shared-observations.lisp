(in-package "SV")
(include-book "source-core-live-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-shared-observed-core-paths*
  (s260-child-paths '("core")
    (s03-child-core-contact-fields
      (set-difference-equal *s260-trace-paths* '(("core" . "done") ("core" . "winner"))))))

(defun s03-close-shared-core-work-probes (sampled state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* ((config (if sampled *s03-source-loadconfig* *s03-fit14-loadconfig*))
       ((mv (vl::vl-loadresult source) state) (vl::vl-load config))
       ((mv err board & bad) (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (mv (list :elaboration err) nil state moddb aliases))
       (core (cdr (assoc-equal "core" (module->insts *s03-service*))))
       ((mv err comb & constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top core) :verbosep nil))
       ((when (or err constraints)) (mv (list :core-compile err constraints) nil state moddb aliases))
       (index (moddb-modname-get-index core moddb))
       (fields (s03-child-core-contact-fields *s03-shared-observed-core-paths*))
       ((mv err probes) (s03-source-probes fields index moddb aliases))
       ((when err) (mv (list :standalone-probe err) nil state moddb aliases))
       (resolved (with-fast-alist comb (svex-alist-compose probes comb)))
       (standalone (s03-lookup-equations (s03-output-keys fields) resolved))
       (bindings (nth 4 (s03-closed-core-overlay sampled)))
       (bound (with-fast-alist bindings (svexlist-rewrite-top (svexlist-subst standalone bindings))))
       (observed (svexlist-rewrite-top
                    (s03-lookup-equations (s03-output-keys *s03-shared-observed-core-paths*)
                                         (s03-core-live-port-table sampled))))
       ((unless (and (equal (len standalone) (len fields))
                     (subsetp-equal (svexlist-vars standalone) (svex-alist-keys bindings))))
        (mv (list :unbound-standalone-probe
                  (set-difference-equal (svexlist-vars standalone) (svex-alist-keys bindings)))
            nil state moddb aliases))
       ((unless (s03-composed-core-term-lists-match-p (svexlist-rewrite-fixpoint bound :count 3)
                                                      (svexlist-rewrite-fixpoint observed :count 3)))
        (mv :different-closed-and-observed-core-probes nil state moddb aliases))
       (data (hons-copy standalone))
       ((mv root table count reversed) (s14-pack-object data nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal data (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases))
       (- (cw "Bound ~x0 shared standalone core probes in the ~x1 service (~x2 packed terms).~%"
              (len fields) (if sampled :fit03 :fit14) count)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-shared-core-work-probe-event (sampled name state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err data state moddb)
      (with-local-stobj aliases
        (mv-let (err data state moddb aliases) (s03-close-shared-core-work-probes sampled state moddb aliases)
          (mv err data state moddb)))
      (if err (er soft 's03-shared-core-work-probe-event "Cannot bind the ~x0 core observations: ~x1"
                  (if sampled :fit03 :fit14) err)
        (value (list 'defconst name (list 's14-unpack-object (kwote (car data)) nil 0 (kwote (cadr data)))))))))

(make-event (s03-shared-core-work-probe-event t '*s03-standalone-fit03-work-probes* state))
(make-event (s03-shared-core-work-probe-event nil '*s03-standalone-fit14-work-probes* state))

(defund s03-standalone-core-work-probes (sampled)
  (if sampled *s03-standalone-fit03-work-probes* *s03-standalone-fit14-work-probes*))

(defund s03-shared-core-work-probe-binding-checked-p (sampled)
  (let* ((table (s03-core-live-port-table sampled))
         (local (s03-standalone-core-work-probes sampled))
         (bindings (nth 4 (s03-closed-core-overlay sampled)))
         (measured (s03-lookup-equations (s03-output-keys *s03-shared-observed-core-paths*) table)))
    (and (s03-known-measured-paths-p *s03-shared-observed-core-paths* table)
         (equal (len local) (len *s03-shared-observed-core-paths*))
         (subsetp-equal (svexlist-vars local) (svex-alist-keys bindings))
         (s03-check-normalized-closed-core-overlay
            (with-fast-alist bindings (svexlist-rewrite-top (svexlist-subst local bindings)))
            (svexlist-rewrite-top measured)))))

(local (defthmd s03-the-shared-observer-uses-the-checked-bound-standalone-expressions
  (and (s03-shared-core-work-probe-binding-checked-p t)
       (s03-shared-core-work-probe-binding-checked-p nil))
  :hints (("Goal" :in-theory (union-theories '((:e s03-shared-core-work-probe-binding-checked-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-normalized-probes-evaluate-through-their-standalone-bindings
  (implies (s03-check-normalized-closed-core-overlay
             (svexlist-rewrite-top (svexlist-subst local bindings)) (svexlist-rewrite-top measured))
    (equal (svexlist-eval measured env) (svexlist-eval local (svex-alist-eval bindings env))))
  :hints (("Goal"
           :use ((:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                      (as (svexlist-rewrite-fixpoint (svexlist-rewrite-top (svexlist-subst local bindings)) :count 3))
                      (bs (svexlist-rewrite-fixpoint (svexlist-rewrite-top measured) :count 3)))
                 (:instance svexlist-rewrite-fixpoint-correct
                      (x (svexlist-rewrite-top (svexlist-subst local bindings))) (count 3) (verbosep nil))
                 (:instance svexlist-rewrite-fixpoint-correct
                      (x (svexlist-rewrite-top measured)) (count 3) (verbosep nil)))
           :in-theory (union-theories '(s03-check-normalized-closed-core-overlay svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-both-actual-work-observers-read-their-own-bound-standalone-core-expressions
  (let ((table (s03-core-live-port-table sampled)))
    (implies (booleanp sampled)
      (equal (s03-measured-paths *s03-shared-observed-core-paths* (svex-alist-eval table env))
             (svexlist-eval (s03-standalone-core-work-probes sampled) (s03-standalone-core-entering-environment sampled env)))))
  :hints (("Goal"
           :cases ((equal sampled t))
           :use (s03-the-shared-observer-uses-the-checked-bound-standalone-expressions
                 (:instance s03-measured-paths-denote
                            (paths *s03-shared-observed-core-paths*) (equations (s03-core-live-port-table sampled)))
                 (:instance s03-the-checked-normalized-probes-evaluate-through-their-standalone-bindings
                            (local (s03-standalone-core-work-probes sampled)) (bindings (nth 4 (s03-closed-core-overlay sampled)))
                            (measured (s03-lookup-equations (s03-output-keys *s03-shared-observed-core-paths*)
                                                            (s03-core-live-port-table sampled)))))
           :in-theory (union-theories '(s03-shared-core-work-probe-binding-checked-p s03-standalone-core-entering-environment
                                        booleanp)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
