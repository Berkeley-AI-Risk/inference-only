(in-package "SV")
(include-book "source-fixed-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-work-contacts*
  (remove-duplicates-equal
   (append *s03-service-contacts*
           (set-difference-equal *s260-trace-paths* '(("core" . "done") ("core" . "winner")))
           '(("tape_ram" . "bp_reg_sync") ("sampler" . "sum_words") ("sampler" . "rows")))))

(defun s03-compile-source-work-contacts (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult source) state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (mv (list :elaboration err) nil state moddb aliases))
       (name (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       ((unless (equal (cdr (assoc-equal name (design->modalist board))) *s03-service*))
        (mv :different-service nil state moddb aliases))
       ((mv err comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top name) :verbosep nil))
       ((when (or err constraints (not (equal next (car *s03-machine*)))))
        (mv (list :compile err constraints) nil state moddb aliases))
       (index (moddb-modname-get-index name moddb))
       ((mv err probes) (s03-source-probes *s03-work-contacts* index moddb aliases))
       ((when err) (mv (list :probe err) nil state moddb aliases))
       (observed (hons-copy (with-fast-alist comb (svex-alist-compose probes comb))))
       ((unless (equal (svex-alist-keys observed) (s03-output-keys *s03-work-contacts*)))
        (mv :unexpected-probe-inventory nil state moddb aliases))
       ((mv root table count reversed) (s14-pack-object observed nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal observed (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases))
       (- (cw "Fit03 work observation table: ~x0 probes (~x1 distinct conses).~%"
              (len observed) count)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-source-work-contacts-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s03-compile-source-work-contacts state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's03-source-work-contacts-event "Work interface preparation failed: ~x0" err)
        (value `(defconst *s03-work-probe-equations*
                  (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s03-source-work-contacts-event state))

(defthm stories260k-fit03-the-expanded-observer-includes-the-certified-source-probes
  (equal (svex-alist-extract (svex-alist-keys (cadr *s03-machine*)) *s03-work-probe-equations*)
         (cadr *s03-machine*))
  :rule-classes nil)
