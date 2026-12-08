(in-package "SV")

(include-book "source-address-buses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s260-address-map-values (rows env)
  (if (endp rows) nil (acons (caar rows) (svexlist-eval (cdar rows) env) (s260-address-map-values (cdr rows) env))))
(defun s260-address-labels (banks)
  (if (endp banks) nil (cons (cons (caar banks) 2) (s260-address-labels (cdr banks)))))
(defconst *s260-address-shape* (append '((:weights . 1) (:rotary . 1) (:tape . 1) (:exp . 1)) (s260-address-labels *s14-bank-address-ports*)))
(defun s260-address-structure (rows)
  (if (endp rows) nil (acons (caar rows) (len (cdar rows)) (s260-address-structure (cdr rows)))))
(defun s260-bind-addresses (shape words)
  (if (endp shape) nil
    (acons (caar shape) (take (cdar shape) words) (s260-bind-addresses (cdr shape) (nthcdr (cdar shape) words)))))
(defthmd s260-address-take-prefix
  (equal (take (len xs) (append xs ys)) (list-fix xs))
  :hints (("Goal" :induct (len xs) :in-theory (enable take list-fix))))
(defthmd s260-address-drop-prefix
  (equal (nthcdr (len xs) (append xs ys)) ys)
  :hints (("Goal" :induct (len xs) :in-theory (enable nthcdr))))
(defthmd s260-bind-physical-fields-to-svex-row
  (implies (equal shape (s260-address-structure rows))
    (equal (s260-bind-addresses shape (svexlist-eval (s260-address-fields rows) env)) (s260-address-map-values rows env)))
  :hints (("Goal" :induct (len rows) :in-theory (enable s260-address-take-prefix s260-address-drop-prefix))))
(defun s260-address-table-typed-p (rows)
  (if (endp rows) t
    (and (equal (s260-address-structure (car rows)) *s260-address-shape*)
         (subsetp-equal (svexlist-vars (s260-address-fields (car rows))) (cdr *s260-address-variables*))
         (s260-address-table-typed-p (cdr rows)))))
(defthmd s260-address-shapes-verified
  (and (equal (len (s260-address-table)) 104) (s260-address-table-typed-p (s260-address-table)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-address-table-typed-p) (:e s260-address-table) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-address-structure-for-pc
  (implies (and (s260-address-table-typed-p rows) (natp pc) (< pc (len rows)))
    (and (equal (s260-address-structure (nth pc rows)) *s260-address-shape*)
         (subsetp-equal (svexlist-vars (s260-address-fields (nth pc rows))) (cdr *s260-address-variables*))))
  :hints (("Goal" :induct (nth pc rows) :in-theory (enable nth))))
(defun s260-address-rows-populated-p (rows)
  (if (endp rows) t (and (consp (car rows)) (consp (cdar rows)) (s260-address-rows-populated-p (cdr rows)))))
(defthmd s260-assoc-row-populated
  (implies (and (s260-address-rows-populated-p rows) (assoc-equal bank rows)) (consp (cdr (assoc-equal bank rows))))
  :hints (("Goal" :induct (len rows) :in-theory (enable assoc-equal))))
(defthmd s260-eval-first-address
  (implies (consp xs) (equal (car (svexlist-eval xs env)) (svex-eval (car xs) env)))
  :hints (("Goal" :expand ((svexlist-eval xs env)))))
(defthmd s260-map-values-lookup
  (implies (s260-address-rows-populated-p rows)
    (equal (assoc-equal bank (s260-address-map-values rows env))
         (if (assoc-equal bank rows) (cons bank (svexlist-eval (cdr (assoc-equal bank rows)) env)) nil)))
  :hints (("Goal" :induct (len rows) :in-theory (enable assoc-equal))))
(defun s260-sampled-read-addresses-ok (args measured indexes)
  (if (endp args) t
    (let* ((arg (car args)) (bank (s14-read-bank arg)) (port (assoc-eq bank measured)))
      (and (or (not port) (equal (cadr port) (* (if (eq bank :rotary) 16 1) (s14-flat-address (acl2::tp-address arg indexes)))))
           (s260-sampled-read-addresses-ok (cdr args) measured indexes)))))
(defthmd s260-address-read-operands-match
  (implies (s260-address-rows-populated-p rows)
    (equal (s260-sampled-read-addresses-ok args (s260-address-map-values rows env) indexes)
         (s14-address-uses-match args rows indexes env)))
  :hints (("Goal" :induct (len args) :in-theory (e/d (s260-map-values-lookup s260-assoc-row-populated s260-eval-first-address s14-address-uses-match s260-sampled-read-addresses-ok)
                              (s260-address-map-values s14-read-bank s14-flat-address acl2::tp-address svex-eval svexlist-eval)))))

(defun s260-bank-write-rows-p (banks rows)
  (if (endp banks) t
    (and (consp (cddr (assoc-equal (caar banks) rows))) (s260-bank-write-rows-p (cdr banks) rows))))
(defun s260-good-address-rows-p (rows)
  (and (s260-address-rows-populated-p rows) (assoc-eq :weights rows) (assoc-eq :exp rows)
       (s260-bank-write-rows-p *s14-bank-address-ports* rows)))
(defun s260-all-good-address-rows-p (rows)
  (if (endp rows) t (and (s260-good-address-rows-p (car rows)) (s260-all-good-address-rows-p (cdr rows)))))
(defthmd s260-good-address-table
  (s260-all-good-address-rows-p (s260-address-table))
  :hints (("Goal" :in-theory (union-theories '((:e s260-all-good-address-rows-p) (:e s260-address-table)) (theory 'minimal-theory)))))
(defthmd s260-good-address-table-member
  (implies (and (s260-all-good-address-rows-p rows) (natp pc) (< pc (len rows)))
           (s260-good-address-rows-p (nth pc rows)))
  :hints (("Goal" :induct (nth pc rows) :in-theory (e/d (nth) (s260-good-address-rows-p)))))
(defthmd s260-writing-bank-has-two-words
  (implies (and (s260-bank-write-rows-p banks rows) (assoc-equal bank banks)) (consp (cddr (assoc-equal bank rows))))
  :hints (("Goal" :induct (len banks) :in-theory (enable assoc-equal))))
(defthmd s260-eval-second-address
  (implies (and (consp xs) (consp (cdr xs))) (equal (cadr (svexlist-eval xs env)) (svex-eval (cadr xs) env)))
  :hints (("Goal" :expand ((svexlist-eval xs env)) :in-theory (enable s260-eval-first-address))))
(defun s260-sampled-addresses-ok (instruction measured idx token i arg0)
  (let* ((op (car instruction)) (dst (cadr instruction)) (bank (car dst)))
    (and (s260-sampled-read-addresses-ok (cddr instruction) measured idx)
         (or (not (assoc-eq bank *s14-bank-address-ports*))
             (equal (caddr (assoc-eq bank measured)) (s14-flat-address (acl2::tp-address dst idx))))
         (case op
           (:embed (equal (cadr (assoc-eq :weights measured)) (s14-flat-address (list :rom :emb 0 token i))))
           (:lut (equal (cadr (assoc-eq :exp measured)) (max 0 (min 4096 (logext 64 arg0)))))
           (otherwise t)))))
(defthmd s260-pc-rows-are-complete
  (implies (and (natp pc) (< pc 104))
           (and (s260-good-address-rows-p (nth pc (s260-address-table)))
                (equal (s260-address-structure (nth pc (s260-address-table))) *s260-address-shape*)
                (subsetp-equal (svexlist-vars (s260-address-fields (nth pc (s260-address-table)))) (cdr *s260-address-variables*))))
  :hints (("Goal" :use (s260-good-address-table s260-address-shapes-verified
                  (:instance s260-good-address-table-member (rows (s260-address-table)))
                  (:instance s260-address-structure-for-pc (rows (s260-address-table))))
           :in-theory (theory 'minimal-theory))))
(defund s260-reference-address-env (i j k ell pos token arg0)
  (pairlis$ (cdr *s260-address-variables*) (list i j k ell pos token arg0)))
(defund s260-reference-index-env (i j k ell pos)
  (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
(defund s260-address-instruction (pc) (nth pc *s14-pc-insns*))
(defthmd s260-applicable-bank-present
  (implies (and (s260-bank-write-rows-p banks rows) (assoc-equal bank banks)) (assoc-equal bank rows))
  :hints (("Goal" :use (s260-writing-bank-has-two-words))))
(defthmd s260-rows-implement-sampled-reference-check
  (implies (and (natp pc) (< pc 104))
   (equal (s260-sampled-addresses-ok (s260-address-instruction pc)
             (s260-address-map-values (nth pc (s260-address-table)) (s260-reference-address-env i j k ell pos token arg0))
             (s260-reference-index-env i j k ell pos) token i arg0)
          (s14-instruction-addresses-ok pc i j k ell pos token arg0)))
  :hints (("Goal" :use (s260-pc-rows-are-complete)
           :in-theory (e/d (s260-sampled-addresses-ok s260-good-address-rows-p s260-address-instruction
                              s260-reference-index-env s260-reference-address-env s14-instruction-addresses-ok s260-address-table
                              s260-address-read-operands-match s260-map-values-lookup s260-assoc-row-populated
                              s260-eval-first-address s260-eval-second-address s260-writing-bank-has-two-words s260-applicable-bank-present)
                            (s260-address-rows-populated-p s260-bank-write-rows-p s260-address-map-values
                             s14-address-uses-match s260-sampled-read-addresses-ok acl2::tp-address
                             s14-flat-address svexlist-eval svex-eval nth assoc-equal)) :do-not-induct t)))

(defthmd s260-pc-does-not-affect-selected-address-row
  (implies (subsetp-equal (svexlist-vars row) (cdr *s260-address-variables*))
    (equal (svexlist-eval row (pairlis$ *s260-address-variables* (list pc i j k ell pos token arg0)))
           (svexlist-eval row (s260-reference-address-env i j k ell pos token arg0))))
  :hints (("Goal" :use ((:instance svexlist-eval-extract-var-superset (x row) (vars (cdr *s260-address-variables*))
                  (env (pairlis$ *s260-address-variables* (list pc i j k ell pos token arg0))))
                (:instance svexlist-eval-extract-var-superset (x row) (vars (cdr *s260-address-variables*))
                  (env (s260-reference-address-env i j k ell pos token arg0))))
           :in-theory (enable s260-reference-address-env svex-env-extract svex-env-fastlookup svex-env-lookup))))
(defthmd s260-address-first-port-is-pc
  (equal (car (s260-port-values (s260-address-input-paths) pre))
         (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
  :hints (("Goal" :in-theory (enable s260-address-input-paths s260-port-values))))
(defthmd s260-address-words-on-edge
  (let* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (implies (and (equal (s260-port-values (s260-address-input-paths) pre) (list pc i j k ell pos token arg0))
                  (natp pc) (< pc 104))
      (equal (s260-port-values (s260-address-output-paths) pre)
             (svexlist-eval (s260-address-fields (nth pc (s260-address-table))) (s260-reference-address-env i j k ell pos token arg0)))))
  :hints (("Goal" :use (stories260k-rtl-physical-ram-and-rom-address-buses-implement-the-per-instruction-address-table
             (:instance s260-address-first-port-is-pc (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
             (:instance s260-pc-does-not-affect-selected-address-row (row (s260-address-fields (nth pc (s260-address-table)))))
             s260-pc-rows-are-complete)
           :in-theory (union-theories '(s260-physical-address-env car-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-active-array-address-is-the-reference-operand-or-destination-address
  (let* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
         (words (s260-port-values (s260-address-output-paths) pre)))
    (implies (and (equal (s260-port-values (s260-address-input-paths) pre) (list pc i j k ell pos token arg0))
                  (natp pc) (< pc 104) (s14-in-address-domain pc i j k ell pos token arg0))
      (s260-sampled-addresses-ok (s260-address-instruction pc) (s260-bind-addresses *s260-address-shape* words)
                                 (s260-reference-index-env i j k ell pos) token i arg0)))
  :hints (("Goal" :use (s260-address-words-on-edge s260-pc-rows-are-complete
             (:instance s260-bind-physical-fields-to-svex-row (shape *s260-address-shape*) (rows (nth pc (s260-address-table)))
                        (env (s260-reference-address-env i j k ell pos token arg0)))
             s260-rows-implement-sampled-reference-check s260-source-address-table-refines-every-reference-read-and-write-address)
           :in-theory (theory 'minimal-theory))) :rule-classes nil)
