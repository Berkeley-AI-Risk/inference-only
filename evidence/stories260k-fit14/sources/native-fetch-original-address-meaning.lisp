(in-package "SV")

(include-book "native-fetch-original-address-cones" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-phase-eval" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-fetch-reference-rom-table ()
  *s14-native-rom-address-table*)

(defund s14-fetch-reference-rom-rows ()
  *s14-native-rom-addr-rows*)

(local
 (defun s14-fetch-rom-rows-p (rows pc)
   (if (endp rows) t
     (and (equal (car rows) (s14-native-rom-address-row pc))
          (s14-fetch-rom-rows-p (cdr rows) (1+ (nfix pc)))))))

(local
 (defun s14-fetch-rom-row-induct (rows pc n)
   (if (or (endp rows) (zp n)) pc
     (s14-fetch-rom-row-induct (cdr rows) (1+ (nfix pc)) (1- n)))))

(local
 (defthmd s14-fetch-rom-row-in-table
   (implies (and (natp n) (< n (len rows)) (natp pc)
                 (s14-fetch-rom-rows-p rows pc))
     (equal (nth n rows) (s14-native-rom-address-row (+ pc n))))
   :hints (("Goal" :induct (s14-fetch-rom-row-induct rows pc n)
     :in-theory (e/d (s14-fetch-rom-rows-p nth) (s14-native-rom-address-row))))))

(local
 (defthmd s14-fetch-rom-pc-table-is-certified
   (and (s14-fetch-rom-rows-p (s14-fetch-reference-rom-rows) 0)
        (equal (len (s14-fetch-reference-rom-rows)) 104))
   :hints (("Goal" :in-theory (union-theories '((:e s14-fetch-reference-rom-rows)
                     (:e len) (:e s14-fetch-rom-rows-p)) (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-rom-row-at-pc
   (implies (and (natp pc) (< pc 104))
     (equal (nth pc (s14-fetch-reference-rom-rows)) (s14-native-rom-address-row pc)))
   :hints (("Goal"
     :use (s14-fetch-rom-pc-table-is-certified
           (:instance s14-fetch-rom-row-in-table (rows (s14-fetch-reference-rom-rows)) (n pc) (pc 0)))
     :in-theory (enable natp)
     :do-not-induct t))))

(local
 (defthmd s14-fetch-evaluated-pc-product-bindings
   (implies (natp pc)
     (equal (svex-alist-eval (list (cons "pc" pc) (cons "product" *s14-stride-actual*)) hw)
            (list (cons "pc" pc) (cons "product" (svex-eval *s14-stride-actual* hw)))))
   :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval-of-quoted svex-kind
                     svex-quote->val natp 4vec-fix 4vec-p)))))

(local
 (defthmd s14-fetch-extract-only-stride-input
   (equal (svex-eval *s14-stride-actual* (svex-env-extract '("i") env))
          (svex-eval *s14-stride-actual* env))
   :hints (("Goal" :use ((:instance svex-eval-extract-var-superset
                 (x *s14-stride-actual*) (vars '("i"))))
     :in-theory (union-theories '((:e subsetp-equal) (:e svex-vars) (:e svarlist-fix))
                   (theory 'minimal-theory))))))

(defun s14-fetch-rom-coordinate-env (i j ell pos token)
  (list (cons "i" i) (cons "j" j) (cons "ell" ell) (cons "pos" pos) (cons "token" token)))

(local
 (defthmd s14-fetch-model-stride-uses-only-i
   (implies (4vec-p i)
     (equal (svex-eval *s14-stride-actual* (s14-fetch-rom-coordinate-env i j ell pos token))
            (s14-stride-value i)))
   :hints (("Goal"
    :use ((:instance s14-fetch-extract-only-stride-input (env (s14-fetch-rom-coordinate-env i j ell pos token))))
    :in-theory (enable s14-fetch-rom-coordinate-env s14-stride-value svex-env-extract svex-env-fastlookup
                      svex-env-lookup svar-fix 4vec-fix)
    :do-not-induct t))))

(defthmd s14-fetch-reference-rom-table-is-the-issued-instruction-address
  (implies (and (natp pc) (< pc 104) (4vec-p i))
    (equal (s14-issued-rom-addresses pc i j ell pos token)
           (svexlist-eval (s14-fetch-reference-rom-table)
               (list* (cons "pc" pc) (cons "product" (s14-stride-value i))
                      (s14-fetch-rom-coordinate-env i j ell pos token)))))
  :hints (("Goal"
    :use (s14-fetch-rom-row-at-pc
          (:instance s14-fetch-evaluated-pc-product-bindings
                     (hw (s14-fetch-rom-coordinate-env i j ell pos token)))
          s14-fetch-model-stride-uses-only-i)
    :in-theory (union-theories '(s14-issued-rom-addresses s14-native-rom-address-row
                 s14-fetch-reference-rom-table s14-fetch-reference-rom-rows s14-fetch-rom-coordinate-env
                 svexlist-eval-of-svexlist-compose svexlist-rewrite-top-correct binary-append
                 car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-composed-stride-samples-old-i
   (equal (svex-eval (svex-compose *s14-stride-actual* (list (cons "i" term))) env)
          (s14-stride-value (svex-eval term env)))
   :hints (("Goal"
     :use ((:instance s14-fetch-extract-only-stride-input
               (env (append (svex-alist-eval (list (cons "i" term)) env) env))))
     :in-theory (enable svex-eval-of-svex-compose s14-stride-value svex-alist-eval
                 svex-env-extract svex-env-fastlookup svex-env-lookup svar-fix
                 4vec-fix return-type-of-svex-eval.val)
     :do-not-induct t))))

(defund s14-fetch-issued-physical-inputs (env)
  (let* ((view (m5d-vg-cursor-view env))
         (i (nth 4 view))
         (token (svex-eval (s14-fetch-original-physical-token-term) env)))
    (list* (cons "pc" (nth 2 view)) (cons "product" (s14-stride-value i))
           (s14-fetch-rom-coordinate-env i (nth 5 view) (nth 7 view) (nth 8 view) token))))

(local
 (defthmd s14-fetch-rom-bindings-evaluate-to-physical-inputs
   (equal (svex-alist-eval (s14-fetch-original-address-bindings) env)
          (s14-fetch-issued-physical-inputs env))
   :hints (("Goal"
     :use ((:instance s14-event-routed-old-field-of-environment (i 2))
           (:instance s14-event-routed-old-field-of-environment (i 4))
           (:instance s14-event-routed-old-field-of-environment (i 5))
           (:instance s14-event-routed-old-field-of-environment (i 7))
           (:instance s14-event-routed-old-field-of-environment (i 8)))
     :in-theory (union-theories '(s14-fetch-original-address-bindings
                s14-fetch-composed-stride-samples-old-i s14-fetch-issued-physical-inputs
                s14-fetch-rom-coordinate-env svex-alist-eval car-cons cdr-cons
                (:e endp) (:e car) (:e cdr) (:e svar-p) (:e svar-fix) (:e equal) (:e natp) (:e <))
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-rom-model-has-only-its-seven-cut-inputs
  (equal (svexlist-eval (s14-fetch-reference-rom-table)
            (svex-env-extract '("pc" "product" "i" "j" "ell" "pos" "token") env))
         (svexlist-eval (s14-fetch-reference-rom-table) env))
  :hints (("Goal"
    :use ((:instance svexlist-eval-extract-var-superset
               (x (s14-fetch-reference-rom-table))
               (vars '("pc" "product" "i" "j" "ell" "pos" "token"))))
    :in-theory (union-theories '((:e subsetp-equal) (:e svexlist-vars) (:e svarlist-fix)
                 (:e s14-fetch-reference-rom-table)) (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-appended-board-state-does-not-change-the-issued-cut
  (equal (svex-env-extract '("pc" "product" "i" "j" "ell" "pos" "token")
            (append (s14-fetch-issued-physical-inputs env) extra))
         (svex-env-extract '("pc" "product" "i" "j" "ell" "pos" "token")
            (s14-fetch-issued-physical-inputs env)))
  :hints (("Goal"
    :in-theory (enable s14-fetch-issued-physical-inputs s14-fetch-rom-coordinate-env
                       svex-env-extract svex-env-fastlookup svex-env-lookup
                       svex-env-lookup-of-append svar-fix hons-assoc-equal)
    :do-not-induct t))))

(local
 (defthmd s14-fetch-table-ignores-board-keys-outside-the-issued-cut
   (equal (svexlist-eval (s14-fetch-reference-rom-table)
               (append (s14-fetch-issued-physical-inputs env) extra))
          (svexlist-eval (s14-fetch-reference-rom-table) (s14-fetch-issued-physical-inputs env)))
   :hints (("Goal"
     :use (s14-fetch-appended-board-state-does-not-change-the-issued-cut
           (:instance s14-fetch-rom-model-has-only-its-seven-cut-inputs
               (env (append (s14-fetch-issued-physical-inputs env) extra)))
           (:instance s14-fetch-rom-model-has-only-its-seven-cut-inputs
               (env (s14-fetch-issued-physical-inputs env))))
     :in-theory (theory 'minimal-theory) :do-not-induct t))))

(local
 (defthmd s14-fetch-eval-rotary-released-address-shift
  (equal (svex-eval (svex-call 'rsh (list 4 term)) env)
         (4vec-rsh 4 (svex-eval term env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply)
                                 (4vec-rsh))))))

(local
 (defthmd s14-fetch-table-query-at-the-prior-physical-cut
   (let* ((view (m5d-vg-cursor-view env))
          (pc (nth 2 view))
          (token (svex-eval (s14-fetch-original-physical-token-term) env)))
     (implies (and (natp pc) (< pc 104) (4vec-p (nth 4 view)))
       (equal (svexlist-eval (s14-fetch-reference-rom-table)
                 (append (s14-fetch-issued-physical-inputs env) env))
              (s14-issued-rom-addresses pc (nth 4 view) (nth 5 view)
                        (nth 7 view) (nth 8 view) token))))
   :hints (("Goal"
     :use ((:instance s14-fetch-reference-rom-table-is-the-issued-instruction-address
              (pc (nth 2 (m5d-vg-cursor-view env))) (i (nth 4 (m5d-vg-cursor-view env)))
              (j (nth 5 (m5d-vg-cursor-view env))) (ell (nth 7 (m5d-vg-cursor-view env)))
              (pos (nth 8 (m5d-vg-cursor-view env)))
              (token (svex-eval (s14-fetch-original-physical-token-term) env)))
           (:instance s14-fetch-table-ignores-board-keys-outside-the-issued-cut (extra env)))
     :in-theory (union-theories '(s14-fetch-issued-physical-inputs) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defun s14-fetch-select-rom-address-expression (family forms)
  (if (eq family :weights) (car forms)
    (svex-call 'rsh (list 4 (cadr forms)))))

(local
 (defthmd s14-fetch-rom-address-expression-selects-the-family
   (implies (and (consp forms) (consp (cdr forms)))
     (equal (svex-eval (s14-fetch-select-rom-address-expression family forms) env)
            (if (eq family :weights) (car (svexlist-eval forms env))
              (4vec-rsh 4 (cadr (svexlist-eval forms env))))))
   :hints (("Goal"
     :in-theory (enable s14-fetch-select-rom-address-expression svexlist-eval-of-cons
                          s14-fetch-eval-rotary-released-address-shift)
     :do-not-induct t))))

(local
 (defthmd s14-fetch-expected-rom-address-is-the-composed-expression
   (equal (s14-fetch-expected-rom-address-term family)
          (svex-rewrite-top
           (svex-compose (s14-fetch-select-rom-address-expression family (s14-fetch-reference-rom-table))
                         (s14-fetch-original-address-bindings))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-expected-rom-address-term
                       s14-fetch-select-rom-address-expression s14-fetch-reference-rom-table)
                      (theory 'minimal-theory))))))

(defthmd s14-fetch-compiled-reference-address-uses-the-actual-prior-cursor
  (let* ((view (m5d-vg-cursor-view env))
         (pc (nth 2 view))
         (token (svex-eval (s14-fetch-original-physical-token-term) env))
         (issued (s14-issued-rom-addresses pc (nth 4 view) (nth 5 view)
                      (nth 7 view) (nth 8 view) token)))
    (implies (and (natp pc) (< pc 104) (4vec-p (nth 4 view)))
      (equal (svex-eval (s14-fetch-expected-rom-address-term family) env)
             (if (eq family :weights) (car issued) (4vec-rsh 4 (cadr issued))))))
  :hints (("Goal"
     :use (s14-fetch-table-query-at-the-prior-physical-cut
           (:instance s14-fetch-rom-address-expression-selects-the-family
                (forms (s14-fetch-reference-rom-table))
                (env (append (s14-fetch-issued-physical-inputs env) env))))
     :in-theory (union-theories '(s14-fetch-expected-rom-address-is-the-composed-expression
               svex-rewrite-top-correct svex-eval-of-svex-compose
               s14-fetch-rom-bindings-evaluate-to-physical-inputs
               (:e s14-fetch-reference-rom-table) (:e consp) (:e cdr))
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-physical-address-equals-the-verified-instruction-address
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (and (member-eq family '(:weights :rotary))
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks family))
                  (equal (svex-eval (s14-fetch-rom-phase-guard family) env) 1))
      (equal (svex-eval (s14-fetch-physical-rom-address-term family) env)
             (svex-eval (s14-fetch-expected-rom-address-term family) env))))
  :hints (("Goal"
     :cases ((eq family :weights))
     :use ((:instance s14-fitted-weight-address-compares-to-the-proved-instruction-address
                      (env (s14-public-native-base 1 rx prior)))
           (:instance s14-fitted-rotary-address-compares-to-the-proved-instruction-address
                      (env (s14-public-native-base 1 rx prior)))
           (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-effect-when-equal (s14-fetch-rom-phase-guard family) 1
                       (s14-public-bit-difference (s14-fetch-physical-rom-address-term family)
                                                  (s14-fetch-expected-rom-address-term family)) 0))))
     :in-theory (union-theories '(s14-fetch-original-rom-address-miter
                  s14-public-bit-difference-means-unequal s14-effect-fit-selects-on-real-four-valued-equality
                  svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) member-equal
                  (:e member-equal) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
