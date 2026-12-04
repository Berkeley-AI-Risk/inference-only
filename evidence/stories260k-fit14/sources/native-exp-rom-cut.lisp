(in-package "SV")
(include-book "native-public-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-fitted-exp-lane-path (lane field)
  (list* "core" "exponential"
         (concatenate 'string "value_mem_value_mem_0_" (str::natstr (nfix lane)) "_s") field))

(defun s14-fitted-exp-image-key (lane)
  (make-svar :name (s14-fitted-exp-lane-path lane "ram_MEM")))

(defun s14-fitted-exp-memory-input-term (lane)
 (let ((seq (car (s14-machine-tables))))
   (with-fast-alist seq
     (svex-lookup (s14-public-register-key (s14-fitted-exp-lane-path lane "mem_t")) seq))))

(defun s14-fitted-exp-lane-constants (lane)
  (s14-public-quote-env
    (remove-assoc-equal (s14-fitted-exp-image-key lane) (cadddr (s14-machine-tables)))))

(defun s14-fitted-exp-normalized-lane (lane)
  (let ((params (s14-fitted-exp-lane-constants lane)))
   (with-fast-alist params
    (svex-rewrite-top (svex-compose (s14-fitted-exp-memory-input-term lane) params)))))

(defun s14-fitted-exp-find-lane-address (term)
 (b* ((pack (cadr (svex-call->args term)))
      (first (cadr (svex-call->args pack)))
      (shift (car (svex-call->args first)))
      (addr (caddr (svex-call->args shift))))
   (and (eq (svex-call->fn term) 'concat) (equal (car (svex-call->args term)) 4)
        (eq (svex-call->fn first) 'partsel) (equal (cadr (svex-call->args first)) 1)
        (eq (svex-call->fn shift) 'concat) (equal (take 2 (svex-call->args shift)) '(2 0))
        (eq (svex-call->fn addr) 'partsel) (equal (take 2 (svex-call->args addr)) '(0 12))
        addr)))

(defun s14-fitted-exp-replace-address (tree needle)
  (declare (xargs :mode :program))
  (cond ((hons-equal tree needle) (svex-var "sampled-exp-address"))
        ((atom tree) tree)
        (t (hons (s14-fitted-exp-replace-address (car tree) needle)
                 (s14-fitted-exp-replace-address (cdr tree) needle)))))

(defun s14-fitted-exp-extract-lanes (lane address)
  (declare (xargs :mode :program))
  (if (<= 8 lane) nil
    (b* ((image (s14-fitted-exp-image-key lane))
         (native (s14-fitted-exp-normalized-lane lane))
         (actual-address (s14-fitted-exp-find-lane-address native))
         ((unless (and actual-address (equal actual-address address)))
          (er hard? 's14-fitted-exp-extract-lanes "Native pROM ~x0 lacks the shared address." lane))
         (cut (s14-fitted-exp-replace-address native actual-address))
         (vars (svex-vars cut))
         ((unless (and (subsetp-equal vars (list "sampled-exp-address" image))
                  (member-equal "sampled-exp-address" vars) (member-equal image vars)))
          (er hard? 's14-fitted-exp-extract-lanes "Unexpected support for pROM ~x0: ~x1" lane (len vars)))
         ((unless (hons-equal native (svex-compose cut (list (cons "sampled-exp-address" address)))))
          (er hard? 's14-fitted-exp-extract-lanes "Address cut does not recompose pROM ~x0." lane)))
      (cons cut (s14-fitted-exp-extract-lanes (1+ lane) address)))))

(make-event
 (b* ((first (s14-fitted-exp-normalized-lane 0))
      (address (s14-fitted-exp-find-lane-address first))
      ((unless address) (er soft 's14-fitted-exp-extract-lanes "Could not identify the pROM address."))
      (sources (s14-fitted-exp-extract-lanes 0 address))
      ((mv id table & backwards) (s14-pack-object address nil 0 nil))
      (- (fast-alist-free table))
      (entries (reverse backwards))
      ((unless (hons-equal address (s14-unpack-object entries nil 0 id)))
       (er soft 's14-fitted-exp-extract-lanes "Shared address DAG did not reconstruct.")))
  (value `(progn (defconst *s14-fitted-exp-common-address*
                     (s14-unpack-object ',entries nil 0 ',id))
                 (defconst *s14-fitted-exp-lookup-forms* ',sources)))))

(defun s14-fitted-exp-cuts-reconstruct (lane cuts address)
  (declare (xargs :measure (len cuts)
                  :hints (("Goal" :in-theory (disable s14-fitted-exp-normalized-lane
                                                     svex-compose hons-equal)))))
  (if (endp cuts) (equal lane 8)
    (and (< lane 8)
         (hons-equal (s14-fitted-exp-normalized-lane lane)
                     (svex-compose (car cuts) (list (cons "sampled-exp-address" address))))
         (s14-fitted-exp-cuts-reconstruct (1+ lane) (cdr cuts) address))))

(assert-event (s14-fitted-exp-cuts-reconstruct
                0 *s14-fitted-exp-lookup-forms* *s14-fitted-exp-common-address*))
