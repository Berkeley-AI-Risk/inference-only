(in-package "SV")
(include-book "source-core-normalization"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-core-reclose-comparison (targets cut closed-equations)
  (b* ((rebuilt (with-fast-alist closed-equations (svex-alist-compose cut closed-equations)))
       (rewrite-rebuilt (svex-alist-rewrite-fixpoint rebuilt :count 2))
       (rewrite-targets (svex-alist-rewrite-fixpoint targets :count 2))
       (differences (with-fast-alist rewrite-targets (s03-svex-alist-differences rewrite-rebuilt rewrite-targets))))
    (list (len cut) (len differences) (take (min 12 (len differences)) differences))))

(defun s03-compare-open-and-closed-core (config variant-outputs state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv err drivers delays state moddb aliases) (s03-flatten-source-core config state moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       (shared (svex-alist-removekeys (append *s03-core-controller-cut* variant-outputs) drivers))
       ((mv actual-comb actual-next actual-constraints) (svex-compose-assigns/delays drivers delays nil))
       ((mv cut-comb cut-next cut-constraints) (svex-compose-assigns/delays shared delays nil))
       ((when (or actual-constraints cut-constraints))
        (mv :unexpected-constraints nil state moddb aliases))
       (cut-comb (s03-canonical-core-alist cut-comb))
       (cut-next (s03-canonical-core-alist cut-next))
       (target-comb (with-fast-alist actual-comb
                      (svex-alist-extract (svex-alist-keys cut-comb) actual-comb)))
       (target-next (with-fast-alist actual-next
                      (svex-alist-extract (svex-alist-keys cut-next) actual-next)))
       (replacements (with-fast-alist actual-comb
                       (svex-alist-extract *s03-core-controller-cut* actual-comb)))
       (comb (s03-core-reclose-comparison target-comb cut-comb replacements))
       (next (s03-core-reclose-comparison target-next cut-next replacements)))
    (mv nil (list (list comb next) cut-comb cut-next target-comb target-next replacements)
        state moddb aliases)))

(defun s03-check-core-reclosure (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv err sampled state moddb aliases)
        (s03-compare-open-and-closed-core *s03-source-loadconfig* *s03-fit03-local-output-keys* state moddb aliases))
       ((when err) (mv (list :fit03 err) nil state moddb aliases))
       ((mv err greedy state moddb aliases)
        (s03-compare-open-and-closed-core *s03-fit14-loadconfig* *s03-fit14-local-output-keys* state moddb aliases))
       ((when err) (mv (list :fit14 err) nil state moddb aliases)))
    (mv nil (list sampled greedy) state moddb aliases)))

(defun s03-core-reclosure-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s03-check-core-reclosure state moddb aliases)
          (mv err result state moddb)))
      (b* (((when err) (er soft 's03-core-reclosure-event "Could not reclose the source core: ~x0" err))
           (summary (strip-cars result))
           (data (hons-copy (strip-cdrs result)))
           ((mv root table count reversed) (s14-pack-object data nil 0 nil))
           (- (fast-alist-free table))
           (entries (reverse reversed))
           ((unless (hons-equal data (s14-unpack-object entries nil 0 root)))
            (er soft 's03-core-reclosure-event "The normalized core expressions failed exact round trip."))
           (- (cw "Closed core driver and delay comparisons: ~x0 (~x1 distinct conses).~%" summary count)))
        (value `(progn (defconst *s03-core-reclosure-identity* ',summary)
                       (defconst *s03-core-cut-tables* (s14-unpack-object ',entries nil 0 ',root))))))))

(make-event (s03-core-reclosure-event state))

(defthm stories260k-fit03-reclosing-the-core-cut-reconstructs-both-rtl-datapaths
  (equal *s03-core-reclosure-identity*
         '(((2108 0 nil) (1759 0 nil)) ((2108 0 nil) (1759 0 nil))))
  :rule-classes nil)

(defthm stories260k-fit03-and-fit14-have-the-same-composed-datapath-at-the-controller-cut
  (and (equal (caar *s03-core-cut-tables*) (caadr *s03-core-cut-tables*))
       (equal (cadar *s03-core-cut-tables*) (cadadr *s03-core-cut-tables*)))
  :rule-classes nil)
