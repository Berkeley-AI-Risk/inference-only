(in-package "SV")

(include-book "source-scratch-defined-before-read" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scalar-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-scalar-key-p (bank) (member-eq bank '(:token :ss :den :a :b :c :e :best :winner)))
(defund s260-scalar-description (bank) (assoc-eq bank *s14-scalar-bank-list*))
(defund s260-scalar-width (bank) (nth 4 (s260-scalar-description bank)))
(defund s260-scalar-output-name (bank operandp)
 (if operandp (cadr (assoc-eq bank *s14-operand-ports*)) (nth 3 (s260-scalar-description bank))))
(defund s260-scalar-sampled-word (bank operandp sample)
 (s260-core-pin (s260-scalar-output-name bank operandp) sample))
(defund s260-scalar-sampled-fetch (bank sample)
 (s260-core-pin (nth 1 (s260-scalar-description bank)) sample))
(defun s260-scalar-store-values (banks target store env)
 (if (atom banks) nil
  (b* (((list bank & & src width) (car banks)) (wire (if (and (eql store 1) (eq bank target)) "result" src)))
    (cons (4vec-concat width (svex-env-lookup wire env) 0) (s260-scalar-store-values (cdr banks) target store env)))))
(defun s260-scalar-row-names-p (banks)
 (if (atom banks) t (b* (((list bank gate & src width) (car banks)))
   (and (integerp width) (stringp gate) (stringp src) (stringp (cadr (assoc-eq bank *s14-operand-ports*))) (s260-scalar-row-names-p (cdr banks))))))
(defthmd s260-string-wire-denotes
 (implies (stringp name) (equal (svex-eval name env) (svex-env-lookup name env)))
 :hints (("Goal" :expand ((svex-eval name env)) :in-theory (enable svex-kind svex-var->name svar-fix))))
(defthmd s260-scalar-write-circuit-denotes-its-word-selection
 (implies (s260-scalar-row-names-p banks) (equal (svexlist-eval (s14-scalar-write-spec banks target store) env)
        (s260-scalar-store-values banks target store env)))
 :hints (("Goal" :induct (len banks)
   :in-theory (e/d (s260-scalar-row-names-p s260-string-wire-denotes s260-literal-word-evaluates s14-scalar-write-spec s260-scalar-store-values svexlist-eval svex-apply svex-rewrite-top-correct)
      (svex-eval 4vec-concat)))))
(defun s260-scalar-capture-values (banks env)
 (if (atom banks) nil
  (b* (((list bank gate & stored width) (car banks)) (held (cadr (assoc-eq bank *s14-operand-ports*))))
    (cons (4vec-concat width (4vec-?* (svex-env-lookup gate env) (svex-env-lookup stored env) (svex-env-lookup held env)) 0)
      (s260-scalar-capture-values (cdr banks) env)))))
(defthmd s260-scalar-fetch-circuit-denotes-its-word-selection
 (implies (s260-scalar-row-names-p banks) (equal (svexlist-eval (s260-scalar-capture-expression banks) env) (s260-scalar-capture-values banks env)))
 :hints (("Goal" :induct (len banks)
    :in-theory (e/d (s260-scalar-row-names-p s260-string-wire-denotes s260-literal-word-evaluates s260-scalar-capture-expression s260-scalar-capture-values svexlist-eval svex-apply)
                    (svex-eval 4vec-concat 4vec-?*)))))

(defun s260-scalar-position (bank rows)
 (if (or (atom rows) (eq (caar rows) bank)) 0 (1+ (s260-scalar-position bank (cdr rows)))))
(defthmd s260-stored-word-at-scalar-position
 (implies (assoc-equal bank rows)
   (equal (nth (s260-scalar-position bank rows) (s260-scalar-store-values rows target store env))
          (4vec-concat (nth 4 (assoc-equal bank rows))
              (svex-env-lookup (if (and (equal store 1) (eq bank target)) "result" (nth 3 (assoc-equal bank rows))) env) 0)))
 :hints (("Goal" :induct (len rows) :in-theory (e/d (s260-scalar-position s260-scalar-store-values assoc-equal nth)
       (4vec-concat svex-env-lookup)))))
(defthmd s260-captured-word-at-scalar-position
 (implies (assoc-equal bank rows)
   (equal (nth (s260-scalar-position bank rows) (s260-scalar-capture-values rows env))
          (4vec-concat (nth 4 (assoc-equal bank rows))
             (4vec-?* (svex-env-lookup (nth 1 (assoc-equal bank rows)) env) (svex-env-lookup (nth 3 (assoc-equal bank rows)) env)
                      (svex-env-lookup (cadr (assoc-eq bank *s14-operand-ports*)) env)) 0)))
 :hints (("Goal" :induct (len rows) :expand ((assoc-equal bank rows))
     :in-theory (e/d (s260-scalar-position s260-scalar-capture-values nth)
            (assoc-equal 4vec-concat 4vec-?* svex-env-lookup)))))
(defthmd s260-scalar-row-properties
 (implies (s260-scalar-key-p bank)
    (and (assoc-equal bank *s14-scalar-bank-list*) (assoc-equal bank *s14-model-banks*) (not (caddr (assoc-equal bank *s14-model-banks*)))
         (posp (s260-scalar-width bank)) (keywordp bank) (not (member-equal bank '(:rom :rotary :weights :tape :kc :vc :exp)))))
 :hints (("Goal" :in-theory (enable s260-scalar-key-p s260-scalar-width s260-scalar-description member-equal assoc-equal))))
(defthmd s260-measured-scalar-list-positions
 (implies (s260-scalar-key-p bank)
 (and (equal (nth (s260-scalar-position bank *s14-scalar-bank-list*) (s260-port-values (s260-child-paths '("core") (s260-scalar-old-names)) pre)) (s260-scalar-sampled-word bank nil pre))
      (equal (nth (s260-scalar-position bank *s14-scalar-bank-list*) (s260-port-values (s260-child-paths '("core") (s260-scalar-names *s14-scalar-bank-list*)) pre)) (s260-scalar-sampled-word bank t pre))
      (equal (s260-scalar-sampled-fetch bank pre)
         (car (s260-selected-request-pair bank *s14-model-banks* (s260-port-values (s260-access-outputs) pre))))))
 :hints (("Goal" :cases ((equal bank :token) (equal bank :ss) (equal bank :den) (equal bank :a) (equal bank :b) (equal bank :c) (equal bank :e) (equal bank :best)) :in-theory (union-theories '(s260-scalar-key-p s260-scalar-sampled-word s260-scalar-sampled-fetch s260-core-pin s260-pin
   s260-scalar-output-name s260-scalar-description (:e assoc-equal) (:e s260-scalar-position) (:e s260-child-paths) (:e s260-scalar-names) (:e s260-scalar-old-names)
   s260-selected-request-pair s260-port-values (:e s260-access-outputs) nth member-equal eq (:e eq) (:e eql) (:e car) (:e cdr) (:e nth) (:e zp) (:e binary-+)
   (:e consp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-selected-scalar-environment
 (implies (s260-scalar-key-p bank)
 (and (equal (svex-env-lookup "result" (s260-scalar-env t pre)) (s260-core-pin "result" pre))
      (equal (svex-env-lookup (nth 3 (s260-scalar-description bank)) (s260-scalar-env t pre)) (s260-scalar-sampled-word bank nil pre))
      (equal (svex-env-lookup (nth 1 (s260-scalar-description bank)) (s260-scalar-env nil pre)) (s260-scalar-sampled-fetch bank pre))
      (equal (svex-env-lookup (nth 3 (s260-scalar-description bank)) (s260-scalar-env nil pre)) (s260-scalar-sampled-word bank nil pre))
      (equal (svex-env-lookup (cadr (assoc-eq bank *s14-operand-ports*)) (s260-scalar-env nil pre)) (s260-scalar-sampled-word bank t pre))))
 :hints (("Goal" :cases ((equal bank :token) (equal bank :ss) (equal bank :den) (equal bank :a) (equal bank :b) (equal bank :c) (equal bank :e) (equal bank :best)) :in-theory (enable s260-scalar-key-p s260-scalar-env s260-scalar-store-fields s260-scalar-capture-fields
       s260-scalar-old-names s260-scalar-names s260-scalar-sampled-word s260-scalar-sampled-fetch s260-scalar-output-name s260-scalar-description
       s260-core-pin s260-pin s260-port-values svex-env-lookup member-equal))))
(defthmd s260-scalar-store-and-fetch-directed-by-measured-controls
 (b* (((mv & pre post) (s260-service-rise prior pins fixed)) (pc (s260-core-pin "pc" pre)) (store (s260-core-pin "store" pre))
      (target (caadr (s260-address-instruction pc))) (w (s260-scalar-width bank)))
 (implies (and (s260-scalar-key-p bank) (4vec-p (car pins)) (4vec-p (cadr pins)) (natp pc) (< pc 104) (bitp store))
  (and (equal (s260-scalar-sampled-word bank nil post)
     (4vec-concat w (if (and (equal store 1) (eq bank target)) (s260-core-pin "result" pre) (s260-scalar-sampled-word bank nil pre)) 0))
       (equal (s260-scalar-sampled-word bank t post) (4vec-concat w (4vec-?* (s260-scalar-sampled-fetch bank pre)
                               (s260-scalar-sampled-word bank nil pre) (s260-scalar-sampled-word bank t pre)) 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-scalar-stores-update-only-the-decoded-destination
    stories260k-rtl-nine-scalar-registers-store-results-and-capture-the-enabled-operands
    (:instance s260-selected-scalar-environment (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
    (:instance s260-measured-scalar-list-positions (pre (mv-nth 2 (s260-service-rise prior pins fixed))))
    (:instance s260-stored-word-at-scalar-position (rows *s14-scalar-bank-list*) (target (caadr (s260-address-instruction (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior pins fixed))))))
       (store (s260-core-pin "store" (mv-nth 1 (s260-service-rise prior pins fixed)))) (env (s260-scalar-env t (mv-nth 1 (s260-service-rise prior pins fixed)))))
    (:instance s260-captured-word-at-scalar-position (rows *s14-scalar-bank-list*) (env (s260-scalar-env nil (mv-nth 1 (s260-service-rise prior pins fixed))))))
  :in-theory (union-theories '(s260-scalar-row-properties s260-scalar-width s260-scalar-description s260-selected-scalar-environment s260-core-pin s260-pin
        s260-address-instruction s260-scalar-write-circuit-denotes-its-word-selection s260-scalar-fetch-circuit-denotes-its-word-selection (:e s260-scalar-row-names-p))
      (theory 'minimal-theory)))))

(defthm s260-scalar-key-is-a-named-operand
 (implies (s260-scalar-key-p bank) (and bank (not (member-equal bank '(:weights :rotary :rom :exp :tape :kc :vc)))))
 :rule-classes nil :hints (("Goal" :in-theory (enable s260-scalar-key-p member-equal))))
(defthmd s260-template-uses-scalar-key
 (implies (s260-scalar-key-p bank) (equal (equal (s14-read-bank arg) bank) (equal (car arg) bank)))
 :hints (("Goal" :use (s260-scalar-key-is-a-named-operand) :in-theory (enable s14-read-bank member-equal))))
(defthmd s260-direct-address-search-finds-scalar-key
 (implies (s260-scalar-key-p bank)
   (iff (s260-first-ordinary-read bank (strip-cars (acl2::tp-args args idx ram rom tape))) (s14-uses-bank args bank)))
 :hints (("Goal" :induct (len args) :in-theory (union-theories '(len s260-first-ordinary-read s14-uses-bank s260-template-uses-scalar-key
      s260-destination-address-bank-survives-resolution (:e s260-scalar-key-p) acl2::tp-args strip-cars atom eq endp
      acl2::tp-address (:e car) (:e cdr) (:e strip-cars) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-scalar-transaction-read-and-write-banks
 (b* ((tx (acl2::m5d-inflight rom s)) (ins (s260-current-reference-instruction s)))
   (implies (and (bitp rx) (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom))
      (and (iff (s260-first-ordinary-read bank (s260-direct-read-addresses tx)) (s14-uses-bank (cddr ins) bank))
           (equal (car (nth 2 tx)) (caadr ins)) (equal (car tx) (car ins)))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
        (:instance s260-current-reference-instruction-is-the-source-site (q (s260-saved-cursor prior fixed)))
        (:instance s260-model-transaction-names-its-instruction-op (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
        (:instance s260-running-transaction-original-read-list (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
        (:instance s260-explicit-args-and-final-address-of-transaction (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor s260-site-explicit-arguments
           s260-destination-address-bank-survives-resolution s260-direct-address-search-finds-scalar-key) (theory 'minimal-theory)))))

(defthmd s260-scalar-instruction-read-strobe
 (implies (s260-scalar-key-p bank)
     (equal (car (s260-selected-request-pair bank *s14-model-banks* (s260-instruction-bank-strobes ins age store)))
          (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) bank)))))
 :hints (("Goal" :use (s260-scalar-row-properties)
    :in-theory (union-theories '(s260-instruction-bank-strobes s260-selected-request-pair-from-instruction eq car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-scalar-fetch-comes-from-the-actual-transaction
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (age (acl2::tp-get :age s)) (tx (acl2::m5d-inflight rom s)) (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
  (implies (and (bitp rx) (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
     (equal (s260-scalar-sampled-fetch bank pre) (s14-b (and (equal age 0) rd)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-physical-request-ports-match-the-live-model s260-scalar-transaction-read-and-write-banks
       (:instance s260-measured-scalar-list-positions (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))) (:instance s260-measured-strobe-equality-determines-bank-flags (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
    :in-theory (union-theories '(s260-scalar-instruction-read-strobe s14-b) (theory 'minimal-theory)))))
(defthmd s260-live-store-is-the-transaction-retirement
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (tx (acl2::m5d-inflight rom s)))
  (implies (and (bitp rx) (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
   (and (equal (s260-core-pin "store" pre) (if (equal (acl2::tp-get :age s) (1- (acl2::tp-slot (car tx)))) 1 0))
        (equal (caadr (s260-address-instruction (s260-core-pin "pc" pre))) (car (nth 2 tx)))
        (natp (s260-core-pin "pc" pre)) (< (s260-core-pin "pc" pre) 104))))
 :hints (("Goal" :use (s260-physical-request-ports-match-the-live-model s260-scalar-transaction-read-and-write-banks
    s260-running-pre-pins-identify-their-program-point (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
    (:instance s260-current-reference-instruction-is-the-source-site (q (s260-saved-cursor prior fixed))))
   :in-theory (union-theories '(s260-measured-strobes s260-reference-strobes s260-core-matches-running-model cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-clocked-known-enable-selects-a-four-state-word
 (and (implies (4vec-p x) (equal (4vec-?* 1 x y) x))
      (implies (4vec-p y) (equal (4vec-?* 0 x y) y)))
 :hints (("Goal" :in-theory (enable 4vec-?* 3vec-?*))))
(defthmd s260-scalar-samples-are-four-state-words
 (4vec-p (s260-scalar-sampled-word bank operandp pre))
 :hints (("Goal" :in-theory (enable s260-scalar-sampled-word s260-measured-word-is-four-state))))
(defthm stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result
 (b* (((mv & pre post) (s260-service-rise prior (list 1 rx) fixed)) (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))
    (width (s260-scalar-width bank)) (fetch (and (equal age 0) (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
    (store (and (equal age (1- (acl2::tp-slot (car tx)))) (eq bank (car (nth 2 tx))))))
 (implies (and (bitp rx) (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
   (and (equal (s260-scalar-sampled-word bank t post) (4vec-concat width (if fetch (s260-scalar-sampled-word bank nil pre) (s260-scalar-sampled-word bank t pre)) 0))
        (equal (s260-scalar-sampled-word bank nil post) (4vec-concat width (if store (s260-core-pin "result" pre) (s260-scalar-sampled-word bank nil pre)) 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-scalar-fetch-comes-from-the-actual-transaction s260-live-store-is-the-transaction-retirement
     (:instance s260-scalar-store-and-fetch-directed-by-measured-controls (pins (list 1 rx))))
   :in-theory (union-theories '(s260-bit-pins-are-four-state s14-b s260-clocked-known-enable-selects-a-four-state-word s260-scalar-samples-are-four-state-words
       (:e 4vec-p) (:e bitp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
