; Discharge the exception positions on the two sampled FETCH clocks and ISSUE.
(in-package "SV")

(include-book "native-joint-ordered-issue" :dir :fit14-ordered-issue
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-issue-immediate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-original-immediate-contacts-establish-the-issue-exception
   (b* ((issue (s14-intake-age-two-state prior rx0 rx1))
        (operand-index (nth 4 (m5d-vg-cursor-view issue)))
        (role (s14-delivery-role operand))
        (arg (list :immediate (acl2::tp-index operand
                               (s14-entry-locals operand-index j k ell pos)))))
     (implies (and (s14-fitted-owner-inputs-known issue 1 rx2)
                   (unsigned-byte-p 9 operand-index)
                   (or (signed-byte-p 64 operand) (eq operand 'acl2::i)))
       (s14-issue-immediate-operand-p role arg prior rx0 rx1 rx2)))
   :hints (("Goal"
     :use ((:instance s14-v2-original-immediate-value-qualifies-both-issue-consumers
             (entry prior) (r0 rx0) (r1 rx1) (rx rx2) (addresses nil) (reads0 nil)))
     :in-theory (union-theories '(s14-issue-immediate-operand-p
           s14-fetch-history-intake-contacts-p s14-short-issue-held-source-p
           s14-delivery-role s14-role-name signed-byte-p integer-range-p
           (:e endp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defund s14-issue-special-row-check-p (bank pc prior rx0 rx1 rx2)
  (let* ((name (s14-role-name bank))
         (row (or (assoc-eq name (s14-intake-ordered-rows pc prior rx0))
                  (assoc-eq name (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1)))))
    (s14-special-sampled-role-checks-p bank (list (nth 2 row) (nth 3 row)) pc prior rx0 rx1 rx2)))

(defthmd s14-a-certified-special-capture-checks-the-selected-fitted-row
  (implies (and (not (eq (s14-role-name bank) :immediate))
                (s14-special-sampled-role-checks-p bank argument pc prior rx0 rx1 rx2))
    (s14-issue-special-row-check-p bank pc prior rx0 rx1 rx2))
  :hints (("Goal"
    :in-theory (union-theories '(s14-issue-special-row-check-p s14-special-sampled-role-checks-p
          s14-intake-argument-p s14-role-name s14-fetch-history-intake-contacts-p
          (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-issue-scheduled-special-rows-p (banks pc prior rx0 rx1 rx2)
  (if (endp banks)
      t
    (and (implies (s14-special-fetch-role-p (car banks))
           (s14-issue-special-row-check-p (car banks) pc prior rx0 rx1 rx2))
         (s14-issue-scheduled-special-rows-p (cdr banks) pc prior rx0 rx1 rx2))))

(local
 (defthmd s14-an-active-special-bank-is-checked-by-its-scheduled-row
   (implies (and (s14-issue-scheduled-special-rows-p banks pc prior rx0 rx1 rx2)
                 (member-equal bank banks)
                 (s14-special-fetch-role-p bank))
     (s14-issue-special-row-check-p bank pc prior rx0 rx1 rx2))
   :hints (("Goal" :induct (len banks)
     :in-theory (union-theories '(s14-issue-scheduled-special-rows-p len member-equal endp)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-sampled-exception-position-uses-its-checked-row
   (b* ((bank (s14-role-name role))
        (row0 (assoc-eq bank (s14-intake-ordered-rows pc prior rx0)))
        (row1 (assoc-eq bank (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1)))
        (row (or row0 row1)))
     (implies (and (s14-issue-special-row-check-p bank pc prior rx0 rx1 rx2)
                   (symbolp bank) (or row0 row1)
                   (equal (car arg) (nth 2 row))
                   (equal (cadr arg) (nth 3 row)))
       (s14-special-sampled-role-checks-p bank arg pc prior rx0 rx1 rx2)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-issue-special-row-check-p s14-special-sampled-role-checks-p
           s14-intake-argument-p s14-fetch-history-intake-contacts-p s14-role-name
           (:e endp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

; The memory arguments are checked by position against the two original FETCH
; snapshots. Immediate operands are rebuilt from the corresponding template.
(defun s14-issue-literal-position-exceptions-p (roles args prior rx0 rx1 rx2)
  (if (endp roles)
      t
    (and (implies (eq (s14-role-name (car roles)) :immediate)
           (s14-issue-immediate-operand-p (car roles) (car args) prior rx0 rx1 rx2))
         (s14-issue-literal-position-exceptions-p (cdr roles) (cdr args) prior rx0 rx1 rx2))))

(local
 (defthmd s14-literal-issue-operands-check-all-original-immediate-positions
   (b* ((issue (s14-intake-age-two-state prior rx0 rx1))
        (i (nth 4 (m5d-vg-cursor-view issue)))
        (env (s14-entry-locals i j k ell pos)))
     (implies (and (s14-fetch-history-template-arguments-p operands)
                   (s14-fitted-owner-inputs-known issue 1 rx2)
                   (unsigned-byte-p 9 i)
                   (s14-issue-literal-position-exceptions-p extra-roles extra-args prior rx0 rx1 rx2))
       (s14-issue-literal-position-exceptions-p
         (append (s14-delivery-roles operands) extra-roles)
         (append (acl2::tp-args operands env ram rom tape) extra-args)
         prior rx0 rx1 rx2)))
   :hints (("Goal" :induct (len operands)
     :in-theory (union-theories '(s14-issue-literal-position-exceptions-p s14-fetch-history-template-arguments-p
           s14-delivery-roles s14-delivery-role s14-role-name s14-read-bank acl2::tp-args
           binary-append endp atom (:induction len) (:e endp) (:e equal) (:e consp) (:e symbolp) car-cons cdr-cons)
        (theory 'minimal-theory)))
    ("Subgoal *1/1"
     :use ((:instance s14-original-immediate-contacts-establish-the-issue-exception
             (operand (car operands))))))))

(local
 (defthm s14-issue-reference-template-arguments-form-a-proper-list
   (true-listp (acl2::tp-args operands locals ram rom tape))
   :rule-classes :type-prescription
   :hints (("Goal" :induct (acl2::tp-args operands locals ram rom tape)
     :in-theory (union-theories '(acl2::tp-args true-listp atom car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-original-issue-template-checks-every-immediate-position
  (b* ((issue (s14-intake-age-two-state prior rx0 rx1))
       (i (nth 4 (m5d-vg-cursor-view issue)))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (args (cadr (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
                     ram rom tape))))
    (implies (and (natp pc) (< pc 104) (s14-fitted-owner-inputs-known issue 1 rx2)
                  (unsigned-byte-p 9 i))
      (s14-issue-literal-position-exceptions-p roles args prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use (s14-fetch-history-every-observed-site-has-its-exact-literal-roles
          (:instance s14-literal-issue-operands-check-all-original-immediate-positions
            (operands (cddr (nth pc *s14-pc-insns*))) (extra-roles nil) (extra-args nil))
          (:instance s14-literal-issue-operands-check-all-original-immediate-positions
            (operands (cddr (nth pc *s14-pc-insns*))) (extra-roles (list :weights))
            (extra-args
              (let* ((words (acl2::tp-args (cddr (nth pc *s14-pc-insns*))
                              (s14-entry-locals (nth 4 (m5d-vg-cursor-view
                                                (s14-intake-age-two-state prior rx0 rx1))) j k ell pos)
                              ram rom tape))
                     (addr (list :rom :emb 0 (cadar words) (cadadr words))))
                (list (list addr (acl2::tp-read addr ram rom tape))))))
          (:instance s14-literal-issue-operands-check-all-original-immediate-positions
            (operands (cddr (nth pc *s14-pc-insns*))) (extra-roles (list :exp))
            (extra-args
              (let* ((words (acl2::tp-args (cddr (nth pc *s14-pc-insns*))
                              (s14-entry-locals (nth 4 (m5d-vg-cursor-view
                                                (s14-intake-age-two-state prior rx0 rx1))) j k ell pos)
                              ram rom tape))
                     (addr (list :rom :exp 0 0 (max 0 (min 4096 (cadar words))))))
                (list (list addr (acl2::tp-read addr ram rom tape)))))))
    :in-theory (union-theories '(s14-selected-entry-decoded-op s14-delivery-program-roles
          acl2::tp-transaction s14-issue-literal-position-exceptions-p
          s14-role-name (:type-prescription s14-issue-reference-template-arguments-form-a-proper-list) acl2::append-to-nil (:e endp) (:e atom) (:e equal) (:e consp) (:e car) (:e cdr)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-checked-sampled-positions-establish-the-issue-exception-operands
  (b* ((positions (s14-fetch-history-positions roles args))
       (reads0 (s14-intake-ordered-rows pc prior rx0))
       (reads1 (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1))
       (names (s14-role-names roles)))
    (implies (and (s14-issue-role-partition-p roles)
                  (s14-fetch-history-roles-have-read-or-immediate-p roles reads0 reads1)
                  (s14-fetch-history-bank-providers-p provider-banks positions reads0)
                  (s14-fetch-history-bank-providers-p provider-banks positions reads1)
                  (subsetp-equal names provider-banks)
                  (subsetp-equal names scheduled-banks)
                  (s14-issue-scheduled-special-rows-p scheduled-banks pc prior rx0 rx1 rx2)
                  (s14-issue-literal-position-exceptions-p roles args prior rx0 rx1 rx2))
      (s14-issue-exception-operand-checks-p roles args pc prior rx0 rx1 rx2)))
  :hints (("Goal" :induct (s14-fetch-history-positions roles args)
    :in-theory (union-theories '(s14-fetch-history-positions
          s14-issue-exception-operand-checks-p s14-issue-role-partition-p
          s14-fetch-history-roles-have-read-or-immediate-p
          s14-issue-literal-position-exceptions-p s14-role-names subsetp-equal endp
          s14-fetch-history-bank-providers-drop-the-first-position acons
          (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-an-active-special-bank-is-checked-by-its-scheduled-row
            (bank (s14-role-name (car roles))) (banks scheduled-banks))
          (:instance s14-sampled-exception-position-uses-its-checked-row
            (role (car roles)) (arg (car args)))
          (:instance s14-fetch-history-provider-lookup
            (bank (s14-role-name (car roles))) (banks provider-banks)
            (positions (s14-fetch-history-positions roles args))
            (rows (s14-intake-ordered-rows pc prior rx0)))
          (:instance s14-fetch-history-provider-lookup
            (bank (s14-role-name (car roles))) (banks provider-banks)
            (positions (s14-fetch-history-positions roles args))
            (rows (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1)))
          (:instance s14-fetch-history-head-position-matches-its-bank-provider
            (bank (s14-role-name (car roles))) (arg (car args))
            (positions (s14-fetch-history-positions (cdr roles) (cdr args)))
            (rows (s14-intake-ordered-rows pc prior rx0)))
          (:instance s14-fetch-history-head-position-matches-its-bank-provider
            (bank (s14-role-name (car roles))) (arg (car args))
            (positions (s14-fetch-history-positions (cdr roles) (cdr args)))
            (rows (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1)))))))
