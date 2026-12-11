(in-package "SV")
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svtv/fsm" :dir :system)

(defun s03-core-saved-width-expressions (keys equations parent-index moddb)
  (declare (xargs :mode :program :stobjs moddb))
  (if (endp keys) (mv nil nil)
    (b* ((path (cons "core" (svar->name (car keys))))
         ((mv err wire & bitsel) (moddb-path->wireidx/decl path parent-index moddb))
         ((when (or err bitsel (zp (wire->width wire)))) (mv (list path err bitsel) nil))
         ((mv err rest) (s03-core-saved-width-expressions (cdr keys) (cdr equations) parent-index moddb)))
      (mv err (cons (svex-call 'concat (list (wire->width wire) (car equations) 0)) rest)))))

(defun s03-compare-core-instance-equations (local parent input-drivers saved compiled parent-index moddb aliases)
  (declare (xargs :mode :program :stobjs (moddb aliases)))
  (b* ((keys (svex-alist-keys local))
       ((mv err input-bindings)
        (with-fast-alist input-drivers
          (s03-parent-bindings-for-core-variables (svex-alist-vars local) parent-index input-drivers moddb aliases)))
       ((when err) (mv (list :inputs err) nil))
       ((mv err output-bindings) (s03-parent-bindings-for-core-variables keys parent-index nil moddb aliases))
       ((when err) (mv (list :outputs err) nil))
       ((mv err local-expressions)
        (if saved (s03-core-saved-width-expressions keys (strip-cdrs local) parent-index moddb)
          (mv nil (strip-cdrs local))))
       ((when err) (mv (list :widths err) nil))
       (renamed (with-fast-alist input-bindings
                  (svexlist-rewrite-top
                   (if compiled (svexlist-subst local-expressions input-bindings)
                     (svexlist-compose local-expressions input-bindings)))))
       (targets (strip-cdrs output-bindings))
       (observed (with-fast-alist parent
                   (svexlist-rewrite-top
                    (if compiled (svexlist-subst targets parent)
                      (svexlist-compose targets parent)))))
       ((unless (or (not compiled)
                    (and (subsetp-equal (svexlist-vars local-expressions) (svex-alist-keys input-bindings))
                         (subsetp-equal (svexlist-vars targets) (svex-alist-keys parent)))))
        (mv :unbound-compiled-core-driver nil))
       ((unless (and (no-duplicatesp-equal keys) (equal (len keys) (len renamed))
                     (equal renamed observed)))
        (mv (if saved :different-saved-equations :different-combinational-equations) nil)))
    (mv nil (if compiled (list keys renamed observed local-expressions input-bindings targets)
              (list keys renamed observed)))))

(defun s03-measure-raw-core-overlay (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult source) state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (mv (list :elaboration err) nil state moddb aliases))
       (service (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       (core (cdr (assoc-equal "core" (module->insts *s03-service*))))
       ((mv err local-comb local-saved constraints moddb aliases)
        (svex-design-flatten-and-normalize (change-design board :top core)))
       ((when (or err constraints)) (mv (list :flatten-core err constraints) nil state moddb aliases))
       ((mv err parent-comb parent-saved constraints moddb aliases)
        (svex-design-flatten-and-normalize (change-design board :top service)))
       ((when (or err constraints)) (mv (list :flatten-service err constraints) nil state moddb aliases))
       (parent-index (moddb-modname-get-index service moddb))
       ((mv err comb) (s03-compare-core-instance-equations local-comb parent-comb nil nil nil parent-index moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       ((mv err saved) (s03-compare-core-instance-equations local-saved parent-saved nil t nil parent-index moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       ((mv resolved-comb resolved-saved constraints) (svex-compose-assigns/delays parent-comb parent-saved nil))
       ((unless (and (not constraints) (equal resolved-saved (car *s03-machine*))))
        (mv :different-compiled-service nil state moddb aliases))
       ((mv err compiled) (s03-compare-core-instance-equations local-saved resolved-saved resolved-comb t t
                                                               parent-index moddb aliases))
       ((when err) (mv (list :compiled-saved err) nil state moddb aliases))
       (data (hons-copy (list comb saved compiled)))
       ((mv root table count reversed) (s14-pack-object data nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal data (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases))
       (- (cw "Fit03 core overlay checks ~x0 normalized combinational, ~x1 normalized saved, and ~x2 compiled saved equations (~x3 distinct conses).~%"
              (len (car comb)) (len (car saved)) (len (car compiled)) count)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-core-raw-overlay-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err data state moddb)
      (with-local-stobj aliases
        (mv-let (err data state moddb aliases) (s03-measure-raw-core-overlay state moddb aliases)
          (mv err data state moddb)))
      (if err (er soft 's03-core-raw-overlay-event "Could not compare normalized source core equations: ~x0" err)
        (value `(defconst *s03-core-raw-overlay* (s14-unpack-object ',(car data) nil 0 ',(cadr data))))))))

(make-event (s03-core-raw-overlay-event state))

(defthm stories260k-fit03-all-normalized-core-equations-reappear-under-the-service-aliases
  (let ((comb (car *s03-core-raw-overlay*)) (saved (cadr *s03-core-raw-overlay*)))
    (and (equal (len (car comb)) 2115)
         (equal (len (car saved)) 1759)
         (equal (cadr comb) (caddr comb))
         (equal (cadr saved) (caddr saved))))
  :hints (("Goal" :in-theory (union-theories '((:e car) (:e cdr) (:e len) (:e equal))
                                            (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-actual-service-updates-every-core-delay-through-its-normalized-driver
  (let ((compiled (caddr *s03-core-raw-overlay*)))
    (and (equal (car compiled) (car (cadr *s03-core-raw-overlay*)))
         (equal (svexlist-eval (cadr compiled) env) (svexlist-eval (caddr compiled) env))))
  :hints (("Goal" :in-theory (union-theories '((:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defund s03-core-saved-alias-expressions () (nth 5 (caddr *s03-core-raw-overlay*)))
(defund s03-core-saved-composed-expressions () (caddr (caddr *s03-core-raw-overlay*)))
(defund s03-core-bound-delay-expressions () (cadr (caddr *s03-core-raw-overlay*)))
(defund s03-core-raw-delay-expressions () (nth 3 (caddr *s03-core-raw-overlay*)))
(defund s03-core-driver-substitution () (nth 4 (caddr *s03-core-raw-overlay*)))

(defund s03-core-saved-words (saved)
  (svexlist-eval (s03-core-saved-alias-expressions) saved))

(defund s03-evaluate-core-delay-drivers (env)
  (svexlist-eval (s03-core-raw-delay-expressions) (svex-alist-eval (s03-core-driver-substitution) env)))

(defund s03-core-clock-composition-checked-p (expressions bindings composed)
  (equal (svexlist-rewrite-top (svexlist-subst expressions bindings)) composed))

(local (defthmd s03-core-evaluate-checked-clock-composition
  (implies (s03-core-clock-composition-checked-p expressions bindings composed)
    (equal (svexlist-eval composed env)
           (svexlist-eval expressions (svex-alist-eval bindings env))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-clock-composition-checked-p
                                       svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-core-saved-aliases-have-the-checked-service-clock-composition
  (s03-core-clock-composition-checked-p (s03-core-saved-alias-expressions)
                                        (car *s03-machine*) (s03-core-saved-composed-expressions))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-clock-composition-checked-p)
                                       (:e s03-core-saved-alias-expressions) (:e s03-core-saved-composed-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-core-drivers-have-the-checked-service-clock-composition
  (s03-core-clock-composition-checked-p (s03-core-raw-delay-expressions)
                                        (s03-core-driver-substitution) (s03-core-bound-delay-expressions))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-clock-composition-checked-p)
                                       (:e s03-core-raw-delay-expressions) (:e s03-core-driver-substitution)
                                       (:e s03-core-bound-delay-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-core-measured-aliases-project-the-compiled-service-state
  (equal (s03-core-saved-words (svex-alist-eval (car *s03-machine*) env))
         (svexlist-eval (s03-core-saved-composed-expressions) env))
  :hints (("Goal"
           :use (s03-core-saved-aliases-have-the-checked-service-clock-composition
                 (:instance s03-core-evaluate-checked-clock-composition
                            (expressions (s03-core-saved-alias-expressions)) (bindings (car *s03-machine*))
                            (composed (s03-core-saved-composed-expressions))))
           :in-theory (union-theories '(s03-core-saved-words)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-core-bound-drivers-use-the-resolved-service-environment
  (equal (s03-evaluate-core-delay-drivers env)
         (svexlist-eval (s03-core-bound-delay-expressions) env))
  :hints (("Goal"
           :use (s03-core-drivers-have-the-checked-service-clock-composition
                 (:instance s03-core-evaluate-checked-clock-composition
                            (expressions (s03-core-raw-delay-expressions)) (bindings (s03-core-driver-substitution))
                            (composed (s03-core-bound-delay-expressions))))
           :in-theory (union-theories '(s03-evaluate-core-delay-drivers)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-core-checked-clock-expressions-are-equal
  (equal (s03-core-saved-composed-expressions) (s03-core-bound-delay-expressions))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-saved-composed-expressions) (:e s03-core-bound-delay-expressions))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-projected-core-state-advances-by-the-bound-source-drivers
  (equal (s03-core-saved-words (mv-nth 0 (s03-work-edge env)))
         (s03-evaluate-core-delay-drivers (s03-engine-rising-env env)))
  :hints (("Goal"
           :use (s03-core-checked-clock-expressions-are-equal
                 (:instance s03-core-measured-aliases-project-the-compiled-service-state
                            (env (s03-engine-rising-env env)))
                 (:instance s03-core-bound-drivers-use-the-resolved-service-environment
                            (env (s03-engine-rising-env env))))
           :in-theory (union-theories '(s03-work-edge mv-nth (:e zp) car-cons) (theory 'minimal-theory))))
  :rule-classes nil)
