(in-package "SV")
(include-book "source-work-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-child-core-control-fields*
  '("rst_n" "cancel" "start" "pc" "age" "pos" "ell" "ii" "jj" "kk"
    "last_q" "busy" "live"))

(defun s03-child-core-contact-fields (paths)
  (if (endp paths) nil
    (let ((path (car paths)))
      (if (and (consp path) (equal (car path) "core"))
          (cons (cdr path) (s03-child-core-contact-fields (cdr paths)))
        (s03-child-core-contact-fields (cdr paths))))))

(defconst *s03-child-core-work-fields* (s03-child-core-contact-fields *s03-work-contacts*))

(defun s03-weight-image-variable-p (vars)
  (if (endp vars) nil
    (or (equal (svar->name (car vars)) '("core" . "weight_rom"))
        (s03-weight-image-variable-p (cdr vars)))))

(defun s03-common-weight-expressions (terms right-visited)
  (if (endp terms) nil
    (let* ((term (car terms))
           (rest (s03-common-weight-expressions (cdr terms) right-visited)))
      (if (and (eq (svex-kind term) :call) (hons-get term right-visited)
               (s03-weight-image-variable-p (svex-vars term)))
          (cons term rest) rest))))

(defun s03-weight-cut-names (count)
  (if (zp count) nil
    (cons (make-svar :name (list 's03-weight-cut count)) (s03-weight-cut-names (1- count)))))

(mutual-recursion
 (defun s03-cut-weight-expression (x substitutions)
   (declare (xargs :measure (svex-count x)))
   (let ((replacement (hons-get x substitutions)))
     (if replacement (cdr replacement)
       (svex-case x :call (svex-call x.fn (s03-cut-weight-expressions x.args substitutions)) :otherwise x))))
 (defun s03-cut-weight-expressions (xs substitutions)
   (declare (xargs :measure (svexlist-count xs)))
   (if (endp xs) nil
     (cons (s03-cut-weight-expression (car xs) substitutions)
           (s03-cut-weight-expressions (cdr xs) substitutions)))))

(defund s03-weight-cut-miter (left right restore left-cut right-cut)
  (and (equal (svex-compose left-cut restore) left)
       (equal (svex-compose right-cut restore) right)
       (not (s03-weight-image-variable-p (svexlist-vars (list left-cut right-cut))))
       (s03-four-state-equal-p left-cut right-cut)))

(defthmd s03-weight-cut-miter-denotes
  (implies (s03-weight-cut-miter left right restore left-cut right-cut)
           (equal (svex-eval left env) (svex-eval right env)))
  :hints (("Goal"
           :use ((:instance s03-four-state-equal-denotes
                            (a left-cut) (b right-cut) (env (append (svex-alist-eval restore env) env)))
                 (:instance svex-eval-of-svex-compose (x left-cut) (a restore))
                 (:instance svex-eval-of-svex-compose (x right-cut) (a restore)))
           :in-theory (union-theories '(s03-weight-cut-miter) (theory 'minimal-theory)))))

; The packed image has 2,600,320 bits. Abstract only ROM-dependent expressions
; shared by both sides. Substituting the actual expressions back must reconstruct
; both original terms exactly before the reduced four-state comparison is used.
(defund s03-core-weight-miters-pass-p (left right)
  (b* (((mv left-order left-visited) (svexlist-toposort (list left) nil nil))
       ((mv & right-visited) (svexlist-toposort (list right) nil nil))
       (shared (s03-common-weight-expressions left-order right-visited))
       (- (fast-alist-free left-visited) (fast-alist-free right-visited))
       (vars (s03-weight-cut-names (len shared)))
       (cuts (pairlis$ shared (svarlist->svexes vars)))
       (restore (pairlis$ vars shared))
       ((with-fast cuts))
       ((with-fast restore)))
    (s03-weight-cut-miter left right restore (s03-cut-weight-expression left cuts)
                          (s03-cut-weight-expression right cuts))))

(defthmd s03-core-weight-miters-denote
  (implies (s03-core-weight-miters-pass-p left right)
           (equal (svex-eval left env) (svex-eval right env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-weight-miters-pass-p s03-weight-cut-miter-denotes)
                                      (theory 'minimal-theory)))))

(defun s03-core-probe-miters-pass-p (xs ys)
  (if (endp xs) (endp ys)
    (and (consp ys)
         (or (equal (car xs) (car ys))
             (if (s03-weight-image-variable-p (svexlist-vars (list (car xs) (car ys))))
                 (s03-core-weight-miters-pass-p (car xs) (car ys))
               (s03-four-state-equal-p (car xs) (car ys))))
         (s03-core-probe-miters-pass-p (cdr xs) (cdr ys)))))

(defthmd s03-core-probe-miters-denote
  (implies (s03-core-probe-miters-pass-p xs ys)
           (equal (svexlist-eval xs env) (svexlist-eval ys env)))
  :hints (("Goal" :induct (s03-core-probe-miters-pass-p xs ys)
           :in-theory (e/d (s03-four-state-equal-denotes s03-core-weight-miters-denote svexlist-eval)
                           (s03-four-state-equal-p s03-core-weight-miters-pass-p)))))

(defun s03-parent-bindings-for-core-variables (keys index comb moddb aliases)
  (declare (xargs :mode :program :stobjs (moddb aliases)))
  (if (endp keys) (mv nil nil)
    (b* ((key (car keys))
         (path (cons "core" (svar->name key)))
         ((mv err wire wire-index bitsel) (moddb-path->wireidx/decl path index moddb))
         ((when (or err bitsel (zp (wire->width wire)))) (mv (list path err bitsel) nil))
         (edge (lhs->svex-zero (lhs-concat (wire->width wire) (get-alias wire-index aliases) nil)))
         (value (if (zp (svar->delay key))
                    (svex-compose edge comb)
                  (svex-add-delay-top edge (svar->delay key))))
         ((mv err rest) (s03-parent-bindings-for-core-variables (cdr keys) index comb moddb aliases)))
      (mv err (acons key value rest)))))

(defun s03-measure-core-instance-terms (fields state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult source) state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (mv (list :elaboration err) nil state moddb aliases))
       (service (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       (core (cdr (assoc-equal "core" (module->insts *s03-service*))))
       ((mv err core-comb & constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top core) :verbosep nil))
       ((when (or err constraints)) (mv (list :core-compile err constraints) nil state moddb aliases))
       (core-index (moddb-modname-get-index core moddb))
       ((mv err probes) (s03-source-probes fields core-index moddb aliases))
       ((when err) (mv (list :core-probe err) nil state moddb aliases))
       (local (with-fast-alist core-comb (svex-alist-compose probes core-comb)))
       (core-probe-keys (s03-output-keys fields))
       (parent-paths (s260-child-paths '("core") fields))
       ((mv err parent-comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top service) :verbosep nil))
       ((when (or err constraints (not (equal next (car *s03-machine*)))))
        (mv (list :service-compile err constraints) nil state moddb aliases))
       (service-index (moddb-modname-get-index service moddb))
       ((mv err bindings) (with-fast-alist parent-comb
                           (s03-parent-bindings-for-core-variables (svex-alist-vars local) service-index
                                                                   parent-comb moddb aliases)))
       ((when err) (mv (list :port-bindings err) nil state moddb aliases))
       (derived (with-fast-alist bindings
                  (svexlist-rewrite-top (svexlist-compose (s03-lookup-equations core-probe-keys local) bindings))))
       (measured (svexlist-rewrite-top
                  (s03-lookup-equations (s03-output-keys parent-paths) *s03-work-probe-equations*)))
       ((unless (and (equal (len derived) (len fields)) (s03-core-probe-miters-pass-p derived measured)))
        (mv :core-term-disagreement nil state moddb aliases))
       (data (hons-copy (list derived measured)))
       ((mv root table count reversed) (s14-pack-object data nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal data (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases))
       (- (cw "Fit03 core instance check: ~x0 ports (~x1 distinct conses).~%" (len derived) count)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-core-instance-event (fields constant-name state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s03-measure-core-instance-terms fields state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's03-core-instance-event "Could not bind the core instance: ~x0" err)
        (value `(defconst ,constant-name
                  (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s03-core-instance-event *s03-child-core-control-fields* '*s03-core-instance-control-equations* state))

(defthm stories260k-fit03-core-instance-control-probes-evaluate-through-standalone-rtl
  (equal (svexlist-eval (car *s03-core-instance-control-equations*) env)
         (svexlist-eval (cadr *s03-core-instance-control-equations*) env))
  :hints (("Goal"
           :use ((:instance s03-core-probe-miters-denote
                            (xs (car *s03-core-instance-control-equations*))
                            (ys (cadr *s03-core-instance-control-equations*))))
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(make-event (s03-core-instance-event *s03-child-core-work-fields* '*s03-core-instance-work-equations* state))

(defthm stories260k-fit03-core-instance-work-probes-evaluate-through-standalone-rtl
  (and (equal (len *s03-child-core-work-fields*) 699)
       (equal (svexlist-eval (car *s03-core-instance-work-equations*) env)
              (svexlist-eval (cadr *s03-core-instance-work-equations*) env)))
  :hints (("Goal"
           :use ((:instance s03-core-probe-miters-denote
                            (xs (car *s03-core-instance-work-equations*))
                            (ys (cadr *s03-core-instance-work-equations*))))
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e car) (:e cdr) (:e len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
