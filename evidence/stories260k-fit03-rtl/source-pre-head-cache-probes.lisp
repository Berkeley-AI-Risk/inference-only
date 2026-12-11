(in-package "SV")
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cache-planes" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-cache-plane-contact-names*
  (remove-duplicates-equal (append *s260-plane-inputs* *s260-cache-output-names* '("DO"))))

(defconst *s03-cache-plane-probe-paths*
  (s260-all-bank-ports *s03-cache-plane-contact-names*))

(defun s03-compile-cache-plane-probes (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult source) state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (mv (list :elaboration err) nil state moddb aliases))
       (service (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       ((unless (equal (cdr (assoc-equal service (design->modalist board))) *s03-service*))
        (mv :different-service nil state moddb aliases))
       ((mv err comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top service) :verbosep nil))
       ((when (or err constraints (not (equal next (car *s03-machine*)))))
        (mv (list :different-transition err constraints) nil state moddb aliases))
       ((mv err probes)
        (s03-source-probes *s03-cache-plane-probe-paths*
                           (moddb-modname-get-index service moddb) moddb aliases))
       ((when err) (mv (list :probe err) nil state moddb aliases))
       (observations (hons-copy (with-fast-alist comb (svex-alist-compose probes comb))))
       ((unless (equal (svex-alist-keys observations) (s03-output-keys *s03-cache-plane-probe-paths*)))
        (mv :different-observation-inventory nil state moddb aliases))
       ((mv root table & reversed) (s14-pack-object observations nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal observations (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-cache-plane-probes-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases)
          (s03-compile-cache-plane-probes state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's03-cache-plane-probes-event "Fit03 cache observation compilation failed: ~x0" err)
        (value `(defconst *s03-cache-plane-probe-equations*
                  (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s03-cache-plane-probes-event state))

(defund s03-cache-plane-clock-equations (highp paths)
  (s03-compose-sampler-fields (s03-output-keys paths) *s03-cache-plane-probe-equations*
                             (if highp (acons "clk" 1 *s03-service-low-state*) *s03-low-clock*)))
