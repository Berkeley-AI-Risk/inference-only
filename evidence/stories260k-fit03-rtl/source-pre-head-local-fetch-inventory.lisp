(in-package "SV")
(include-book "source-pre-head-fetch-local-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observer-reference-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(defun s03-requested-local-fetch-roles (banks operands)
  (if (endp banks) nil
    (let* ((bank (caar banks))
           (rest (s03-requested-local-fetch-roles (cdr banks) operands)))
      (if (and (not (member-equal bank '(:kc :vc))) (s14-uses-bank operands bank))
          (cons bank rest) rest))))

(local (defthmd s03-a-binary-read-gate-selects-at-most-its-own-role
  (implies (bitp gate)
    (equal (strip-cars (append (s260-observed-lane gate bank address word) tail))
           (if (equal gate 1) (cons bank (strip-cars tail)) (strip-cars tail))))
  :hints (("Goal"
           :in-theory (union-theories '(bitp s260-observed-lane binary-append strip-cars
                                        car-cons cdr-cons (:e equal) (:e eql) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defund s03-checked-local-fetch-gate-p (model operands pre)
  (b* (((list bank read & stored bits) model)
       (operand (cadr (assoc-equal bank *s14-operand-ports*)))
       (gate (if stored
                 (s260-common-enable (s260-port-values
                   (s260-scalar-fetch-ports bits (concatenate 'string operand "_bit")) pre))
               (s260-core-pin read pre))))
    (or (member-equal bank '(:kc :vc))
        (equal gate (if (s14-uses-bank operands bank) 1 0))))))

(local (defun s03-checked-local-fetch-gates-p (banks operands pre)
  (if (endp banks) t
    (and (s03-checked-local-fetch-gate-p (car banks) operands pre)
         (s03-checked-local-fetch-gates-p (cdr banks) operands pre)))))

(local (defthmd s03-checked-local-read-gates-produce-exactly-the-requested-bank-names
  (implies (s03-checked-local-fetch-gates-p banks operands pre)
    (equal (strip-cars (s260-local-bank-rows banks nil pre post))
           (s03-requested-local-fetch-roles banks operands)))
  :hints (("Goal"
           :induct (s03-checked-local-fetch-gates-p banks operands pre)
           :expand ((s03-requested-local-fetch-roles banks operands)
                    (s260-local-bank-rows banks nil pre post)
                    (s03-checked-local-fetch-gates-p banks operands pre)
                    (strip-cars nil))
           :in-theory (union-theories '((:induction s03-checked-local-fetch-gates-p)
                                        s03-checked-local-fetch-gate-p
                                        s03-a-binary-read-gate-selects-at-most-its-own-role
                                        endp (:e bitp) (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-a-requested-local-role-occurs-in-the-original-bank-inventory
  (implies (member-equal role (s03-requested-local-fetch-roles banks operands))
    (member-equal role (strip-cars banks)))
  :hints (("Goal" :induct (len banks)
           :in-theory (e/d (s03-requested-local-fetch-roles strip-cars len member-equal)
                           (s14-uses-bank))))))

(defthmd s03-if-the-local-inventory-is-unique-so-are-the-requested-fetch-roles
  (implies (no-duplicatesp-equal (strip-cars banks))
    (no-duplicatesp-equal (s03-requested-local-fetch-roles banks operands)))
  :hints (("Goal" :induct (len banks)
           :in-theory (e/d (s03-requested-local-fetch-roles strip-cars len no-duplicatesp-equal
                            s03-a-requested-local-role-occurs-in-the-original-bank-inventory)
                           (s14-uses-bank)))))

(local (defthmd s03-an-immediate-template-operand-does-not-select-a-bank
  (implies (not (consp operand)) (not (s14-read-bank operand)))
  :hints (("Goal" :in-theory (enable s14-read-bank) :do-not-induct t))))

(local (defthmd s03-a-requested-template-bank-appears-in-the-reference-role-list
  (implies (and bank (s14-uses-bank operands bank))
    (member-equal bank (s03-reference-template-read-roles operands)))
  :hints (("Goal" :induct (len operands)
           :in-theory (e/d (s14-uses-bank s03-reference-template-read-roles len member-equal
                            s03-an-immediate-template-operand-does-not-select-a-bank)
                           (s14-read-bank))))))

(defthmd s03-requested-local-fetch-roles-are-a-subset-of-the-template-roles
  (implies (not (member-equal nil (strip-cars banks)))
    (subsetp-equal (s03-requested-local-fetch-roles banks operands)
                   (s03-reference-template-read-roles operands)))
  :hints (("Goal" :induct (len banks)
           :in-theory (e/d (s03-requested-local-fetch-roles strip-cars len subsetp-equal
                            s03-a-requested-template-bank-appears-in-the-reference-role-list)
                           (s14-uses-bank)))))

(local (defthmd s03-a-local-observer-row-agrees-with-the-checked-scalar-or-array-inventory
  (let ((bank (car model)))
    (implies (member-equal model *s14-model-banks*)
      (and (equal (assoc-equal bank *s14-model-banks*) model)
           (implies (cadddr model) (equal (s03-scalar-bank-row bank) model))
           (implies (and (not (cadddr model)) (not (member-equal bank '(:kc :vc))))
                    (s03-ordinary-reference-bank-row bank)))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal s03-scalar-bank-row s03-ordinary-reference-bank-row
                                        car-cons cdr-cons (:e assoc-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-scalar-read-enable-inventory-uses-the-fifth-model-field
  (implies (equal (s03-scalar-bank-row (car model)) model)
    (equal (s03-scalar-observer-fetch-paths (car model))
           (s260-scalar-fetch-ports (car (cddddr model))
             (concatenate 'string (cadr (assoc-equal (car model) *s14-operand-ports*)) "_bit"))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-observer-fetch-paths nth)
           :do-not-induct t))))

(local (defthmd s03-each-compiled-local-fetch-gate-agrees-with-the-released-instruction
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddr (nth pc *s14-pc-insns*))))
    (implies (and (member-equal model *s14-model-banks*)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (s03-checked-local-fetch-gate-p model operands observed-pre)))
  :hints (("Goal"
           :use (s03-a-local-observer-row-agrees-with-the-checked-scalar-or-array-inventory
                 s03-the-scalar-read-enable-inventory-uses-the-fifth-model-field
                 (:instance s03-the-observer-ordinary-fetch-enable-is-high-exactly-for-a-template-read
                            (bank (car model)))
                 (:instance s03-the-observer-scalar-fetch-enable-is-high-exactly-for-a-template-read
                            (bank (car model))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-checked-local-fetch-gate-p
                                          car-cons cdr-cons (:e equal) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defun s03-fitted-local-fetch-proof-instances (models)
  (if (endp models) nil
    (cons `(:instance s03-each-compiled-local-fetch-gate-agrees-with-the-released-instruction
                      (model ',(car models)))
          (s03-fitted-local-fetch-proof-instances (cdr models))))))

(local (make-event
  (b* ((env '(s03-source-edge-environment prior pin (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (instances (s03-fitted-local-fetch-proof-instances *s14-model-banks*)))
    `(defthmd s03-the-fitted-local-fetch-inventory-agrees-with-the-released-instruction
       (implies (and (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit))
                     (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc 0 i j k ell pos limit))
                     (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" ,pre) 0))
         (s03-checked-local-fetch-gates-p *s14-model-banks* (cddr (nth pc *s14-pc-insns*)) ,observed-pre))
       :hints (("Goal"
                :use ,instances
                :in-theory (union-theories '(s03-checked-local-fetch-gates-p car-cons cdr-cons
                                             (:e endp) (:e member-equal) (:e equal))
                                           (theory 'minimal-theory))
                :do-not-induct t))))))

(defthmd s03-the-actual-local-fetch-observer-reports-only-the-required-distinct-bank-roles
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (roles (strip-cars (s260-local-bank-rows *s14-model-banks* nil observed-pre observed-post))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal roles (s03-requested-local-fetch-roles *s14-model-banks* operands))
           (no-duplicatesp-equal roles)
           (subsetp-equal roles (s03-reference-template-read-roles operands)))))
  :hints (("Goal"
           :use (s03-the-fitted-local-fetch-inventory-agrees-with-the-released-instruction
                 (:instance s03-checked-local-read-gates-produce-exactly-the-requested-bank-names
                            (banks *s14-model-banks*) (operands (cddr (nth pc *s14-pc-insns*)))
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-if-the-local-inventory-is-unique-so-are-the-requested-fetch-roles
                                          s03-requested-local-fetch-roles-are-a-subset-of-the-template-roles
                                          (:e no-duplicatesp-equal) (:e strip-cars) (:e member-equal) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
