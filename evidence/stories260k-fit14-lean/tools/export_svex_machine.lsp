; Export ACL2's compiled `*s14-native-service-machine*` (`(seq pre post params)`)
; from the prepared hardware files (`mapped.v`, `native-primitives.sv`) and
; public `native-machine-inputs.lisp` into a topological SVEX DAG file
; (`s14-native-machine.dag`) verified by Lean's `verify-inputs --svex-machine`.
;
; Usage (in a working directory containing `mapped.v`, `native-primitives.sv`,
; and `native-machine-inputs.lisp`, with `ACL2_SYSTEM_BOOKS` pointing to the
; patched ACL2 8.7 Community Books):
;   "$ACL2" < /path/to/tools/export_svex_machine.lsp

(include-book "centaur/vl/loader/top" :dir :system :ttags :all)
(include-book "centaur/sv/vl/top" :dir :system :ttags :all)
(include-book "oslib/ls" :dir :system :ttags :all)
(include-book "centaur/sv/mods/compile" :dir :system :ttags :all)
(ld "native-machine-inputs.lisp")
(in-package "SV")
(set-slow-alist-action nil)

(defun s14-named-port-probes (specs modidx moddb aliases)
  (declare (xargs :mode :program :stobjs (moddb aliases)))
  (if (endp specs) (mv nil nil)
    (b* (((list raw path bit) (car specs))
         ((mv err wire wireidx bitsel) (moddb-path->wireidx/decl path modidx moddb))
         ((when (or err bitsel)) (mv (list raw path err bitsel) nil))
         ((wire w) wire)
         ((unless (and (natp bit) (<= w.low-idx bit) (< bit (+ w.low-idx w.width))))
          (mv (list raw path :out-of-bounds bit w.low-idx w.width) nil))
         (shift (if w.revp (- (+ -1 w.width w.low-idx) bit) (- bit w.low-idx)))
         (expr (lhs->svex-zero (lhs-concat 1 (lhs-rsh shift (get-alias wireidx aliases)) nil)))
         ((mv err rest) (s14-named-port-probes (cdr specs) modidx moddb aliases)))
      (mv err (acons raw expr rest)))))

(defun s14-require-known (xs table)
  (if (endp xs) nil
    (if (hons-get (car xs) table) (s14-require-known (cdr xs) table)
      (cons (car xs) (s14-require-known (cdr xs) table)))))

(defun s14-composed-probes (xs updates)
  (if (endp xs) nil
    (acons (caar xs) (svex-compose (cdar xs) updates) (s14-composed-probes (cdr xs) updates))))

(defun s14-circuit-dependencies (pending seen vecs inputs)
  (declare (xargs :mode :program))
  (if (endp pending) (mv seen inputs)
    (let* ((v (car pending)) (rest (cdr pending)) (pair (hons-get v vecs)))
      (cond ((hons-get v seen) (s14-circuit-dependencies rest seen vecs inputs))
            (pair (s14-circuit-dependencies (append (svex-vars (cdr pair)) rest)
                    (hons-acons v (cdr pair) seen) vecs inputs))
            (t (s14-circuit-dependencies rest (hons-acons v :external seen) vecs (cons v inputs)))))))

(defun s14-static-key-env (pairs)
  (if (endp pairs) nil
    (acons (make-svar :name (caar pairs)) (cdar pairs) (s14-static-key-env (cdr pairs)))))

(defun s14-export-machine (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err val state moddb)
      (with-local-stobj aliases
        (mv-let (err val state moddb aliases)
          (b* (((mv (vl::vl-loadresult src) state)
                (vl::vl-load (vl::make-vl-loadconfig
                              :start-files '("mapped.v" "native-primitives.sv")
                              :search-path '(".") :include-dirs '(".")
                              :defines (vl::vl-make-initial-defines '("SYNTHESIS")))))
               ((mv err board & bad)
                (vl::vl-design->sv-design "stories260k_board" src.design (vl::make-vl-simpconfig)))
               ((when (or err (vl::vl-design->mods bad)))
                (mv :cannot-elaborate-qualified-board nil state moddb aliases))
               (service (change-design board :top "stories260k_service"))
               ((mv err comb seq constraints & & & moddb aliases)
                (svex-design-compile service :verbosep nil))
               ((when (or err constraints))
                (mv :cannot-close-service nil state moddb aliases))
               (index (moddb-modname-get-index (design->top service) moddb))
               ((mv err pre) (s14-named-port-probes acl2::*s14-physical-pre-contacts* index moddb aliases))
               ((when err) (mv :pre-edge-port-lookup err state moddb aliases))
               ((mv err post) (s14-named-port-probes acl2::*s14-physical-post-contacts* index moddb aliases))
               ((when err) (mv :post-edge-port-lookup err state moddb aliases))
               (pre (with-fast-alist comb (s14-composed-probes pre comb)))
               (post (with-fast-alist comb (s14-composed-probes post comb)))
               (seeds (set::union (svex-alist-vars pre) (svex-alist-vars post)))
               ((mv seen inputs) (with-fast-alist seq (s14-circuit-dependencies seeds nil seq nil)))
               (params (s14-static-key-env acl2::*s14-native-static-paths*))
               (free (with-fast-alist params (s14-require-known inputs params)))
               ((unless (and (set-equiv free '("uart_rx_d" "service_rst_n" "core_clk"))
                             (no-duplicatesp-equal (strip-cars pre))
                             (no-duplicatesp-equal (strip-cars post))))
                (mv :unexpected-external-input-or-ambiguous-contact free state moddb aliases))
               (- (cw "Certified machine export: ~x0 pre, ~x1 post, ~x2 comb, ~x3 seq, ~x4 seen, ~x5 params. Free: ~x6.~%"
                      (len pre) (len post) (len comb) (len seq) (len seen) (len params) free))
               (- (fast-alist-free seen)))
            (mv nil (list seq pre post params) state moddb aliases))
          (mv err val state moddb)))
      (mv err val state))))

(acl2::make-event
  (b* (((mv err val state) (s14-export-machine state))
       ((when err) (acl2::er acl2::soft 's14-export "Export failed: ~x0 ~x1" err val)))
    (acl2::value `(acl2::defconst *s14-exported-machine* ',val))))

(acl2::set-raw-mode-on!)

(cl:destructuring-bind (seq pre post params) *s14-exported-machine*
  (cl:let ((node-id (cl:make-hash-table :test 'cl:eq))
           (nodes nil)
           (next-id 0))
    (cl:labels ((intern-svex (x)
                  (cl:multiple-value-bind (id found) (cl:gethash x node-id)
                    (cl:if found id
                      (cl:let ((rec
                                (cl:cond
                                  ((svex-case x :quote)
                                   (cl:let ((v (svex-quote->val x)))
                                     (cl:list :q (4vec->upper v) (4vec->lower v))))
                                  ((svex-case x :var)
                                   (cl:list :v (svex-var->name x)))
                                  (t
                                   (cl:list* :c (svex-call->fn x)
                                             (cl:mapcar #'intern-svex (svex-call->args x)))))))
                        (cl:let ((id next-id))
                          (cl:incf next-id)
                          (cl:setf (cl:gethash x node-id) id)
                          (cl:push rec nodes)
                          id))))))
      (cl:let ((seq-ids (cl:loop :for (k . e) :in seq :collect (cl:cons k (intern-svex e))))
               (pre-ids (cl:loop :for (k . e) :in pre :collect (cl:cons k (intern-svex e))))
               (post-ids (cl:loop :for (k . e) :in post :collect (cl:cons k (intern-svex e)))))
        (cl:with-open-file (out "s14-native-machine.dag" :direction :output :if-exists :supersede)
          (cl:let ((cl:*print-circle* nil) (cl:*print-pretty* nil)
                   (cl:*print-base* 10) (cl:*print-radix* nil)
                   (cl:*package* (cl:find-package "SV")))
            (cl:format out "NODES ~D~%" next-id)
            (cl:loop :for n :in (cl:nreverse nodes)
                     :do (cl:write n :stream out) (cl:terpri out))
            (cl:format out "SEQ ~D~%" (cl:length seq-ids))
            (cl:dolist (p seq-ids) (cl:write p :stream out) (cl:terpri out))
            (cl:format out "PRE ~D~%" (cl:length pre-ids))
            (cl:dolist (p pre-ids) (cl:write p :stream out) (cl:terpri out))
            (cl:format out "POST ~D~%" (cl:length post-ids))
            (cl:dolist (p post-ids) (cl:write p :stream out) (cl:terpri out))
            (cl:format out "PARAMS ~D~%" (cl:length params))
            (cl:dolist (p params)
              (cl:let ((v (cl:cdr p)))
                (cl:write (cl:list (cl:car p) (4vec->upper v) (4vec->lower v)) :stream out)
                (cl:terpri out)))))
        (cl:format t "Exported s14-native-machine.dag (~D nodes, ~D seq, ~D pre, ~D post, ~D params).~%"
                   next-id (cl:length seq-ids) (cl:length pre-ids) (cl:length post-ids) (cl:length params))))))
