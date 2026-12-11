(in-package "SV")
(include-book "source-core-cut-semantics"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-shared-core-state-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-core-expression-comparison"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-check-normalized-closed-core-overlay (left right)
  (s03-composed-core-term-lists-match-p (svexlist-rewrite-fixpoint left :count 3)
                                        (svexlist-rewrite-fixpoint right :count 3)))

(defun s03-resolved-closed-core-expressions (local parent input-drivers parent-index moddb aliases)
  (declare (xargs :mode :program :stobjs (moddb aliases)))
  (b* ((keys (svex-alist-keys local))
       ((mv err input-bindings)
        (with-fast-alist input-drivers
          (s03-parent-bindings-for-core-variables (svex-alist-vars local) parent-index input-drivers moddb aliases)))
       ((when err) (mv (list :inputs err) nil))
       ((mv err output-bindings) (s03-parent-bindings-for-core-variables keys parent-index nil moddb aliases))
       ((when err) (mv (list :outputs err) nil))
       ((mv err local-expressions) (s03-core-saved-width-expressions keys (strip-cdrs local) parent-index moddb))
       ((when err) (mv (list :widths err) nil))
       (targets (strip-cdrs output-bindings))
       ((unless (and (subsetp-equal (svexlist-vars local-expressions) (svex-alist-keys input-bindings))
                     (subsetp-equal (svexlist-vars targets) (svex-alist-keys parent))
                     (no-duplicatesp-equal keys)))
        (mv :unbound-or-duplicate-compiled-core-driver nil))
       (renamed (with-fast-alist input-bindings
                  (svexlist-rewrite-top (svexlist-subst local-expressions input-bindings))))
       (observed (with-fast-alist parent
                   (svexlist-rewrite-top (svexlist-subst targets parent)))))
    (mv nil (list keys renamed observed local-expressions input-bindings targets))))

(defun s03-measure-closed-standalone-core-in-the-actual-service (sampled state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* ((config (if sampled *s03-source-loadconfig* *s03-fit14-loadconfig*))
       ((mv (vl::vl-loadresult source) state) (vl::vl-load config))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (mv (list :elaboration err) nil state moddb aliases))
       (service (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       ((mv err comb saved constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top service) :verbosep nil))
       ((unless (and (not err) (not constraints)
                     (equal saved (car (if sampled *s03-machine* (s260-machine))))))
        (mv :compiled-service-mismatch nil state moddb aliases))
       (index (moddb-modname-get-index service moddb))
       (closed (s03-core-actual-shared-table sampled t))
       ((mv err result) (s03-resolved-closed-core-expressions closed saved comb index moddb aliases))
       ((when err) (mv (list :closed-standalone-drivers err) nil state moddb aliases))
       (data (hons-copy result))
       ((mv root table count reversed) (s14-pack-object data nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal data (s14-unpack-object entries nil 0 root)))
        (mv :cannot-recover-closed-driver-binding nil state moddb aliases))
       (- (cw "Extracted ~x0 fully composed standalone core state equations for the ~x1 service (~x2 packed terms).~%"
              (len (car result)) (if sampled :sampled :greedy) count)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-closed-standalone-core-binding-event (sampled name state)
 (declare (xargs :mode :program :stobjs state))
 (with-local-stobj moddb
   (mv-let (err data state moddb)
     (with-local-stobj aliases
       (mv-let (err data state moddb aliases)
         (s03-measure-closed-standalone-core-in-the-actual-service sampled state moddb aliases)
         (mv err data state moddb)))
     (if err (er soft 's03-closed-standalone-core-binding-event "Cannot compare the resolved core expressions: ~x0" err)
       (value (list 'defconst name (list 's14-unpack-object (kwote (car data)) nil 0 (kwote (cadr data)))))))))

(make-event (s03-closed-standalone-core-binding-event t '*s03-closed-fit03-core-overlay* state))
(make-event (s03-closed-standalone-core-binding-event nil '*s03-closed-fit14-core-overlay* state))

(defund s03-closed-core-overlay (sampled)
  (if sampled *s03-closed-fit03-core-overlay* *s03-closed-fit14-core-overlay*))

(defund s03-closed-core-states-for-variant (sampled saved)
  (svexlist-eval (nth 5 (s03-closed-core-overlay sampled)) saved))

(defund s03-standalone-core-entering-environment (sampled high)
  (svex-alist-eval (nth 4 (s03-closed-core-overlay sampled)) high))

(defthm stories260k-fit03-both-compiled-core-overlays-check-all-1759-standalone-transition-equations
  (and (equal (len (car (s03-closed-core-overlay t))) 1759)
       (equal (car (s03-closed-core-overlay t)) (car (s03-closed-core-overlay nil)))
       (s03-check-normalized-closed-core-overlay (cadr (s03-closed-core-overlay t)) (caddr (s03-closed-core-overlay t)))
       (s03-check-normalized-closed-core-overlay (cadr (s03-closed-core-overlay nil)) (caddr (s03-closed-core-overlay nil))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-closed-core-overlay) (:e car) (:e cdr) (:e len)
                                        (:e equal) (:e s03-check-normalized-closed-core-overlay))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
