(in-package "SV")

(include-book "native-fetch-observer-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fitted-fetch-payload"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-literal-rom-rows" :dir :fit14-fetch-rom
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-intake-writeback-transaction" :dir :fit14-fetch-intake
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s14-fetch-history-banks*
  (append *s14-effect-banks* '(:tape :weights :rotary :kc :vc :exp :immediate)))

(defun s14-fetch-history-template-arguments-p (operands)
  (if (endp operands)
      t
    (and (let ((x (car operands)))
           (if (consp x)
               (and (symbolp (car x)) (not (eq (car x) :immediate)))
             (or (signed-byte-p 64 x) (eq x 'acl2::i))))
         (s14-fetch-history-template-arguments-p (cdr operands)))))

(local
 (defun s14-fetch-history-catalog-matches-p (observed program)
   (if (endp observed)
       (not program)
     (let ((roles (cadar observed))
           (ins (car program)))
       (and (consp program)
            (equal (caar observed) (car ins))
            (equal roles (s14-delivery-program-roles ins))
            (subsetp-equal (s14-role-names roles) *s14-fetch-history-banks*)
            (s14-fetch-history-template-arguments-p (cddr ins))
            (s14-fetch-history-catalog-matches-p (cdr observed) (cdr program)))))))

(local
 (assert-event (s14-fetch-history-catalog-matches-p *s14-native-observer-roles* *s14-pc-insns*)))

(local
 (defun s14-fetch-history-catalog-index (pc observed program)
   (if (zp pc)
       (list (car observed) (car program))
     (s14-fetch-history-catalog-index (1- pc) (cdr observed) (cdr program)))))

(local
 (defthmd s14-fetch-history-checked-catalog-entry
   (implies (and (natp pc) (< pc (len observed))
                 (s14-fetch-history-catalog-matches-p observed program))
      (let* ((decode (nth pc observed)) (ins (nth pc program)) (roles (cadr decode)))
        (and (equal (car decode) (car ins))
             (equal roles (s14-delivery-program-roles ins))
             (subsetp-equal (s14-role-names roles) *s14-fetch-history-banks*)
             (s14-fetch-history-template-arguments-p (cddr ins)))))
   :hints (("Goal" :induct (s14-fetch-history-catalog-index pc observed program)
            :do-not '(generalize)
            :in-theory (e/d (s14-fetch-history-catalog-matches-p)
                            (s14-delivery-program-roles s14-fetch-history-template-arguments-p
                             subsetp-equal s14-role-names))))))

(defthmd s14-fetch-history-every-observed-site-has-its-exact-literal-roles
  (let* ((decode (nth pc *s14-native-observer-roles*))
         (ins (nth pc *s14-pc-insns*))
         (roles (cadr decode)))
    (implies (and (natp pc) (< pc 104))
      (and (equal (car decode) (car ins))
           (equal roles (s14-delivery-program-roles ins))
           (subsetp-equal (s14-role-names roles) *s14-fetch-history-banks*)
           (s14-fetch-history-template-arguments-p (cddr ins)))))
  :hints (("Goal"
           :use ((:instance s14-fetch-history-checked-catalog-entry
                    (observed *s14-native-observer-roles*) (program *s14-pc-insns*)))
           :in-theory (union-theories '((:e s14-fetch-history-catalog-matches-p) (:e len) (:e natp))
                                       (theory 'minimal-theory))
           :do-not-induct t)))

(local
 (defthmd s14-fetch-history-arguments-and-roles-extend-in-order
   (implies (and (s14-fetch-history-template-arguments-p operands)
                 (s14-fetch-history-argument-shape-p extra-roles extra-args))
      (s14-fetch-history-argument-shape-p
        (append (s14-delivery-roles operands) extra-roles)
        (append (acl2::tp-args operands index ram rom tape) extra-args)))
   :hints (("Goal" :induct (len operands)
            :in-theory (e/d (s14-fetch-history-argument-shape-p
                              s14-fetch-history-template-arguments-p s14-delivery-roles
                              s14-delivery-role s14-read-bank s14-role-name acl2::tp-args acl2::tp-address)
                             (acl2::tp-read acl2::tp-index acl2::tp-indices s14-operand-expression
                              signed-byte-p nth))))))

(local
 (defthmd s14-fetch-history-arguments-without-an-indexed-read
   (implies (s14-fetch-history-template-arguments-p operands)
      (s14-fetch-history-argument-shape-p
        (append (s14-delivery-roles operands) nil)
        (acl2::tp-args operands index ram rom tape)))
   :hints (("Goal" :induct (len operands)
            :in-theory (e/d (s14-fetch-history-argument-shape-p
                              s14-fetch-history-template-arguments-p s14-delivery-roles
                              s14-delivery-role s14-read-bank s14-role-name acl2::tp-args acl2::tp-address)
                             (acl2::tp-read acl2::tp-index acl2::tp-indices s14-operand-expression
                              signed-byte-p nth))))))

(local
 (defthmd s14-fetch-history-arguments-with-an-indexed-read
   (implies (and (s14-fetch-history-template-arguments-p operands)
                 (or (eq bank :weights) (eq bank :exp)) (consp address))
      (s14-fetch-history-argument-shape-p
        (append (s14-delivery-roles operands) (list bank))
        (append (acl2::tp-args operands index ram rom tape) (list (list address value)))))
   :hints (("Goal"
            :use ((:instance s14-fetch-history-arguments-and-roles-extend-in-order
                     (extra-roles (list bank)) (extra-args (list (list address value)))))
            :in-theory (union-theories '(s14-fetch-history-argument-shape-p s14-role-name
                      (:e equal) (:e consp) (:e endp) car-cons cdr-cons)
                        (theory 'minimal-theory))
            :do-not-induct t))))

(defthmd s14-fetch-history-original-arguments-have-the-observed-positional-shape
  (let* ((decode (nth pc *s14-native-observer-roles*))
         (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos) ram rom tape)))
    (implies (and (natp pc) (< pc 104))
      (and (equal (car tx) (car decode))
           (s14-fetch-history-argument-shape-p (cadr decode) (cadr tx)))))
  :hints (("Goal" :use s14-fetch-history-every-observed-site-has-its-exact-literal-roles
           :in-theory (union-theories '(s14-selected-entry-decoded-op acl2::tp-transaction
                 s14-delivery-program-roles s14-fetch-history-arguments-without-an-indexed-read
                 s14-fetch-history-arguments-with-an-indexed-read
                 (:e endp) (:e atom) (:e consp) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-history-aligned-phase-has-the-literal-template-transaction
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view))
       (rom (acl2::stories260k-fixed-rom)))
    (implies (s14-fetch-reference-cursor-aligned-p prior ref)
      (and (equal (acl2::tp-get :age ref) (nth 3 view))
           (equal (s14-m1-effective-txn ref rom)
                  (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))))
  :hints (("Goal"
           :use ((:instance s14-fetch-aligned-live-phase-uses-the-literal-cursor-transaction
                    (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
                    (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                    (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                    (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
                 (:instance s14-intake-slot-transaction-is-the-literal-original-cursor-transaction
                    (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
                    (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                    (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                    (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                    (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
                    (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p
                 s14-fetch-literal-live-decode acl2::m5d-cursor-transaction)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund s14-fetch-history-positions-at-clock (prior ref)
  (let ((pc (nth 2 (m5d-vg-cursor-view prior))))
    (s14-fetch-history-positions (cadr (nth pc *s14-native-observer-roles*))
      (cadr (s14-m1-effective-txn ref (acl2::stories260k-fixed-rom))))))

(defthmd s14-fetch-history-sampled-banks-select-the-literal-reference-arguments
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref)))
       (rom (acl2::stories260k-fixed-rom))
       (rows (s14-fetch-observer-table-rows pc age prior rx)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref))
      (equal (s14-fetch-history-read-arguments (s14-fetch-history-positions-at-clock prior ref) rows)
             (s14-fetch-m1-phase-arguments ref rom))))
  :hints (("Goal"
           :use (s14-fetch-history-aligned-phase-has-the-literal-template-transaction
                 s14-fetch-history-table-rows-have-the-scheduled-banks
                 s14-fetch-history-every-observed-site-has-its-exact-literal-roles
                 (:instance s14-fetch-history-original-arguments-have-the-observed-positional-shape
                   (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
                   (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
                   (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
                   (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
                   (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-fetch-history-all-104-sites-select-the-original-phase-argument-positions
                   (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
                   (args (cadr (s14-m1-effective-txn ref (acl2::stories260k-fixed-rom)))))
                 (:instance s14-fetch-history-row-selection-is-its-scheduled-bank-selection
                   (positions (s14-fetch-history-positions-at-clock prior ref))
                   (rows (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view prior))
                           (nfix (acl2::tp-get :age ref)) prior rx))
                   (banks (s14-operand-fetch-banks-at-age (nth 2 (m5d-vg-cursor-view prior))
                           (nfix (acl2::tp-get :age ref)))))
                 (:instance s14-fetch-history-reference-phase-is-the-original-argument-slice
                   (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
                 s14-fetch-history-positions-at-clock)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-history-per-bank-data-supplies-the-exact-original-payload
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (rows (s14-fetch-observer-table-rows pc age prior rx)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-fetch-history-bank-providers-p *s14-fetch-history-banks*
                    (s14-fetch-history-positions-at-clock prior ref) rows))
      (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx
         (acl2::stories260k-fixed-rom) ref)))
  :hints (("Goal"
           :use (s14-fetch-history-sampled-banks-select-the-literal-reference-arguments
                 (:instance s14-fetch-history-every-observed-site-has-its-exact-literal-roles
                   (pc (nth 2 (m5d-vg-cursor-view prior))))
                 (:instance s14-fetch-history-bank-providers-give-the-exact-routed-phase
                   (roles (cadr (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-native-observer-roles*)))
                   (args (cadr (s14-m1-effective-txn ref (acl2::stories260k-fixed-rom))))
                   (rows (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view prior))
                           (nfix (acl2::tp-get :age ref)) prior rx))
                   (banks *s14-fetch-history-banks*)))
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-fetch-history-positions-at-clock
                 s14-fitted-fetch-payloads-agree-with-original-instruction s14-fetch-observer-table-rows
                 s14-fetch-table-roles s14-fetch-determined-site nth (:e zp) (:e binary-+) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
