; If an ordinary bank occurs twice in one decoded instruction, both
; positions demand the same source reference before the observer runs.
(in-package "SV")

(include-book "native-fetch-observer-original" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-fetch-operands-of-bank (bank operands)
  (if (endp operands)
      nil
    (if (equal (s14-read-bank (car operands)) bank)
        (cons (car operands) (s14-fetch-operands-of-bank bank (cdr operands)))
      (s14-fetch-operands-of-bank bank (cdr operands)))))

(defun s14-fetch-operand-descriptors-match-p (operands arg)
  (if (endp operands)
      t
    (and (equal (car operands) arg)
         (s14-fetch-operand-descriptors-match-p (cdr operands) arg))))

(defthmd s14-first-selected-operand-is-in-the-literal-instruction
  (let ((chosen (s14-fetch-operands-of-bank bank operands)))
    (implies (consp chosen)
      (and (member-equal (car chosen) operands)
           (equal (s14-read-bank (car chosen)) bank))))
  :hints (("Goal"
    :induct (s14-fetch-operands-of-bank bank operands)
    :in-theory (union-theories '(s14-fetch-operands-of-bank member-equal
          endp car-cons cdr-cons (:e consp))
       (theory 'minimal-theory)))))

(defun s14-fetch-ordinary-bank-sharing-p (banks operands)
  (if (endp banks)
      t
    (let ((sel (s14-fetch-operands-of-bank (car banks) operands)))
      (and (s14-fetch-operand-descriptors-match-p sel (car sel))
           (s14-fetch-ordinary-bank-sharing-p (cdr banks) operands)))))

(defun s14-fetch-catalog-shares-only-identical-ordinary-arguments-p (n)
  (if (zp n) t
    (and (s14-fetch-ordinary-bank-sharing-p *s14-effect-banks* (cddr (nth (1- n) *s14-pc-insns*)))
         (s14-fetch-catalog-shares-only-identical-ordinary-arguments-p (1- n)))))

(defthmd s14-all-fitted-sites-share-only-identical-ordinary-operands
  (s14-fetch-catalog-shares-only-identical-ordinary-arguments-p 104)
  :hints (("Goal" :in-theory
    (union-theories '((:e s14-fetch-catalog-shares-only-identical-ordinary-arguments-p))
       (theory 'minimal-theory)))))

(local
 (defthmd s14-fetch-each-checked-pc-has-ordinary-source-sharing
   (implies (and (natp pc) (natp n) (< pc n)
                 (s14-fetch-catalog-shares-only-identical-ordinary-arguments-p n))
     (s14-fetch-ordinary-bank-sharing-p *s14-effect-banks* (cddr (nth pc *s14-pc-insns*))))
   :hints (("Goal" :induct (s14-fetch-catalog-shares-only-identical-ordinary-arguments-p n)
     :in-theory (e/d (s14-fetch-catalog-shares-only-identical-ordinary-arguments-p)
                    (nth s14-fetch-ordinary-bank-sharing-p)))
    ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-fetch-sharing-of-a-bank-in-the-catalog
   (let ((sel (s14-fetch-operands-of-bank bank operands)))
     (implies (and (member-equal bank banks) (s14-fetch-ordinary-bank-sharing-p banks operands))
       (s14-fetch-operand-descriptors-match-p sel (car sel))))
   :hints (("Goal" :induct (len banks)
     :in-theory (enable s14-fetch-ordinary-bank-sharing-p member-equal)))))

(defthmd s14-a-fitted-ordinary-source-bank-shares-only-its-own-argument
  (b* ((opnds (cddr (nth pc *s14-pc-insns*)))
       (chosen (s14-fetch-operands-of-bank bank opnds)))
    (implies (and (natp pc) (< pc 104) (member-equal bank *s14-effect-banks*))
      (s14-fetch-operand-descriptors-match-p chosen (car chosen))))
  :hints (("Goal"
    :use (s14-all-fitted-sites-share-only-identical-ordinary-operands
          (:instance s14-fetch-each-checked-pc-has-ordinary-source-sharing (n 104))
          (:instance s14-fetch-sharing-of-a-bank-in-the-catalog
            (banks *s14-effect-banks*) (operands (cddr (nth pc *s14-pc-insns*)))))
    :in-theory (union-theories '((:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-ordinary-source-bank-is-distinct-from-an-indexed-or-immediate-role
   (implies (member-equal bank *s14-effect-banks*)
     (and (symbolp bank)
          (not (member-equal bank '(:immediate :weights :exp)))))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e symbolp)
                    (:e car) (:e cdr) (:e endp))
         (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-no-role-for-the-bank-means-no-bank-arguments
   (implies (not (member-equal bank (s14-role-names roles)))
     (equal (s14-fetch-history-bank-arguments bank (s14-fetch-history-positions roles args)) nil))
   :hints (("Goal" :induct (s14-fetch-history-positions roles args)
     :in-theory (enable s14-role-names s14-fetch-history-bank-arguments
                  s14-fetch-history-positions member-equal)))))

(local
 (defthmd s14-fetch-ordinary-position-filter-reads-the-selected-source-descriptors
   (implies (and (member-equal bank *s14-effect-banks*)
                 (s14-fetch-history-template-arguments-p operands)
                 (not (member-equal bank (s14-role-names extra-roles))))
     (equal (s14-fetch-history-bank-arguments bank
              (s14-fetch-history-positions
                (append (s14-delivery-roles operands) extra-roles)
                (append (acl2::tp-args operands env ram rom tape) extra-args)))
            (acl2::tp-args (s14-fetch-operands-of-bank bank operands) env ram rom tape)))
   :hints (("Goal"
     :induct (len operands)
     :in-theory (e/d (s14-fetch-operands-of-bank s14-fetch-history-bank-arguments
             s14-fetch-history-positions s14-fetch-history-template-arguments-p
             s14-delivery-roles s14-delivery-role s14-role-name s14-read-bank acl2::tp-args
             s14-ordinary-source-bank-is-distinct-from-an-indexed-or-immediate-role
             s14-fetch-no-role-for-the-bank-means-no-bank-arguments)
            (acl2::tp-address acl2::tp-read acl2::tp-index s14-operand-expression signed-byte-p))))))

(local
 (defthmd s14-fetch-ordinary-position-filter-without-a-late-indexed-read
   (implies (and (member-equal bank *s14-effect-banks*)
                 (s14-fetch-history-template-arguments-p operands))
     (equal (s14-fetch-history-bank-arguments bank
              (s14-fetch-history-positions (append (s14-delivery-roles operands) nil)
                (acl2::tp-args operands env ram rom tape)))
            (acl2::tp-args (s14-fetch-operands-of-bank bank operands) env ram rom tape)))
   :hints (("Goal"
     :induct (len operands)
     :in-theory (e/d (s14-fetch-operands-of-bank s14-fetch-history-bank-arguments
             s14-fetch-history-positions s14-fetch-history-template-arguments-p
             s14-delivery-roles s14-delivery-role s14-role-name s14-read-bank acl2::tp-args
             s14-ordinary-source-bank-is-distinct-from-an-indexed-or-immediate-role)
            (acl2::tp-address acl2::tp-read acl2::tp-index s14-operand-expression signed-byte-p))))))

(local
 (defthmd s14-fetch-ordinary-bank-excludes-each-late-indexed-role
   (implies (member-equal bank *s14-effect-banks*)
     (and (not (member-equal bank (s14-role-names '(:weights))))
          (not (member-equal bank (s14-role-names '(:exp))))))
   :hints (("Goal"
     :use s14-ordinary-source-bank-is-distinct-from-an-indexed-or-immediate-role
     :in-theory (union-theories '(member-equal (:e s14-role-names) (:e equal)
           (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-ordinary-position-filter-on-a-literal-transaction
   (implies (and (member-equal bank *s14-effect-banks*)
                 (s14-fetch-history-template-arguments-p (cddr ins)))
     (equal (s14-fetch-history-bank-arguments bank
              (s14-fetch-history-positions (s14-delivery-program-roles ins)
                (cadr (acl2::tp-transaction (list ins env) ram rom tape))))
            (acl2::tp-args (s14-fetch-operands-of-bank bank (cddr ins)) env ram rom tape)))
   :hints (("Goal"
     :cases ((equal (car ins) :embed) (equal (car ins) :lut))
     :in-theory (union-theories '(s14-delivery-program-roles acl2::tp-transaction
           s14-fetch-ordinary-bank-excludes-each-late-indexed-role
           s14-fetch-ordinary-position-filter-reads-the-selected-source-descriptors
           s14-fetch-ordinary-position-filter-without-a-late-indexed-read
           (:e consp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fitted-ordinary-bank-positions-are-literal-source-operands
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view))
       (rom (acl2::stories260k-fixed-rom))
       (dec (s14-selected-entry-decoded-op pc (nth 4 view) (nth 5 view) (nth 6 view)
                                         (nth 7 view) (nth 8 view)))
       (ops (cddar dec)))
    (implies (and (natp pc) (< pc 104)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (member-equal bank *s14-effect-banks*))
      (equal (s14-fetch-history-bank-arguments bank (s14-fetch-history-positions-at-clock prior ref))
             (acl2::tp-args (s14-fetch-operands-of-bank bank ops) (cadr dec)
               (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))))
  :hints (("Goal"
    :use (s14-fetch-history-aligned-phase-has-the-literal-template-transaction
          (:instance s14-fetch-history-every-observed-site-has-its-exact-literal-roles
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-fetch-ordinary-position-filter-on-a-literal-transaction
            (ins (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-pc-insns*))
            (env (s14-entry-locals (nth 4 (m5d-vg-cursor-view prior))
                   (nth 5 (m5d-vg-cursor-view prior)) (nth 6 (m5d-vg-cursor-view prior))
                   (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))))
            (rom (acl2::stories260k-fixed-rom))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-fetch-history-positions-at-clock s14-selected-entry-decoded-op
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-identical-reference-descriptors-have-one-address-and-value
   (let* ((key (acl2::tp-address arg env))
          (word (acl2::tp-read key ram rom tape)))
     (implies (and (consp arg) (s14-fetch-operand-descriptors-match-p operands arg))
       (s14-fetch-history-row-matches-arguments (list bank nil key word)
         (acl2::tp-args operands env ram rom tape))))
   :hints (("Goal"
     :induct (len operands)
     :in-theory (e/d (s14-fetch-operand-descriptors-match-p acl2::tp-args
             s14-fetch-history-row-matches-arguments)
            (acl2::tp-address acl2::tp-read acl2::tp-index))))))

(defthmd s14-fitted-ordinary-bank-positions-share-the-template-reference-value
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view))
       (rom (acl2::stories260k-fixed-rom))
       (dec (s14-selected-entry-decoded-op pc (nth 4 view) (nth 5 view) (nth 6 view)
                                         (nth 7 view) (nth 8 view)))
       (ops (cddar dec)) (arg (car (s14-fetch-operands-of-bank bank ops)))
       (key (acl2::tp-address arg (cadr dec)))
       (value (acl2::tp-read key (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
    (implies (and (natp pc) (< pc 104)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (member-equal bank *s14-effect-banks*) (consp arg))
      (s14-fetch-history-row-matches-arguments (list bank nil key value)
        (s14-fetch-history-bank-arguments bank
          (s14-fetch-history-positions-at-clock prior ref)))))
  :hints (("Goal"
    :use (s14-fitted-ordinary-bank-positions-are-literal-source-operands
          (:instance s14-a-fitted-ordinary-source-bank-shares-only-its-own-argument
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-fetch-identical-reference-descriptors-have-one-address-and-value
            (operands (s14-fetch-operands-of-bank bank
                        (cddr (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-pc-insns*))))
            (arg (car (s14-fetch-operands-of-bank bank
                    (cddr (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-pc-insns*)))))
            (env (cadr (s14-selected-entry-decoded-op (nth 2 (m5d-vg-cursor-view prior))
                   (nth 4 (m5d-vg-cursor-view prior)) (nth 5 (m5d-vg-cursor-view prior))
                   (nth 6 (m5d-vg-cursor-view prior)) (nth 7 (m5d-vg-cursor-view prior))
                   (nth 8 (m5d-vg-cursor-view prior)))))
            (rom (acl2::stories260k-fixed-rom))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-selected-entry-decoded-op car-cons cdr-cons
          (:e nth) (:e zp) (:e binary-+))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
