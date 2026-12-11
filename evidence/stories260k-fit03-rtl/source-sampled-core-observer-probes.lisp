(in-package "SV")
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observer" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-core-issue-busy-paths*
  '(("core" "divider" . "busy_q") ("core" "root" . "busy_q")))

(defun s03-core-bank-observer-paths (banks)
  (if (endp banks) nil
    (b* (((list bank read write stored bits) (car banks))
         ((list & operand &) (assoc-eq bank *s14-operand-ports*))
         (next (s03-core-bank-observer-paths (cdr banks)))
         ((when (member-eq bank '(:kc :vc))) next)
         ((when stored)
          (append (s260-scalar-fetch-ports bits (concatenate 'string operand "_bit"))
                  (list (cons "core" stored) (cons "core" operand))
                  next))
         ((list & addr write-addr) (assoc-eq bank *s14-bank-address-ports*)))
      (append (list (cons "core" read) (cons "core" write)
                    (cons "core" addr) (cons "core" write-addr) (cons "core" operand))
              next))))

(defconst *s03-core-effect-input-paths*
  (remove-duplicates-equal
   (append '(("core" . "pc") ("core" . "age") ("core" . "op") ("core" . "issue") ("core" . "store")
             ("core" . "multiply") ("core" . "use_w10") ("core" . "result")
             ("core" . "weight_read") ("core" . "weight_addr") ("core" . "weight_q")
             ("core" . "exp_value") ("core" "exponential" . "request_valid_i")
             ("core" "exponential" . "index_i") ("core" "exponential" . "value_o")
             ("core" "rotary_rom" . "CE") ("core" "rotary_rom" . "AD") ("core" "rotary_rom" . "DO"))
           *s03-core-issue-busy-paths*
           (s260-operand-outputs)
           (s03-core-bank-observer-paths *s14-model-banks*)
           (s260-all-bank-ports '("CEA" "CEB" "ADA" "ADB" "DI" "DO"))
           (s260-child-paths '("tape_ram") '("CEA" "CEB" "ADA" "ADB" "DI" "DO")))))

(defconst *s03-extra-core-effect-input-paths*
  (set-difference-equal *s03-core-effect-input-paths* *s03-work-contacts*))

(defun s03-compile-extra-core-effect-probes (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv source state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" (vl::vl-loadresult->design source) (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (mv (list :elaboration err) nil state moddb aliases))
       (name (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       ((unless (equal (cdr (assoc-equal name (design->modalist board))) *s03-service*))
        (mv :different-service nil state moddb aliases))
       ((mv err comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top name) :verbosep nil))
       ((when (or err constraints (not (equal next (car *s03-machine*)))))
        (mv (list :compile err constraints) nil state moddb aliases))
       ((mv err probes)
        (s03-source-probes *s03-extra-core-effect-input-paths* (moddb-modname-get-index name moddb) moddb aliases))
       ((when err) (mv (list :probe err) nil state moddb aliases))
       (observed (hons-copy (with-fast-alist comb (svex-alist-compose probes comb))))
       ((unless (equal (svex-alist-keys observed) (s03-output-keys *s03-extra-core-effect-input-paths*)))
        (mv :unexpected-probe-inventory nil state moddb aliases))
       ((mv root table & reversed) (s14-pack-object observed nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal observed (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases))
       (- (cw "Fit03 source work observer authenticated ~x0 additional port probes.~%" (len observed))))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-extra-core-effect-probe-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases)
          (s03-compile-extra-core-effect-probes state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's03-extra-core-effect-probe-event "Core effect probe preparation failed: ~x0" err)
        (value `(defconst *s03-extra-core-effect-probe-equations*
                  (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s03-extra-core-effect-probe-event state))

(defthmd s03-every-core-effect-input-is-present-in-the-exact-released-source-observer
  (and (s03-known-measured-paths-p *s03-core-effect-input-paths*
                                  (append *s03-extra-core-effect-probe-equations* *s03-work-probe-equations*))
       (not (intersectp-equal (svex-alist-keys *s03-extra-core-effect-probe-equations*)
                              (svex-alist-keys *s03-work-probe-equations*))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e append) (:e intersectp-equal)
                                        (:e svex-alist-keys))
                                      (theory 'minimal-theory)))))

(defund s03-core-effect-probe-pair (env pre post)
  (mv (append (svex-alist-eval *s03-extra-core-effect-probe-equations* (acons "clk" 0 env)) pre)
      (append (svex-alist-eval *s03-extra-core-effect-probe-equations* (s03-engine-rising-env env)) post)))
