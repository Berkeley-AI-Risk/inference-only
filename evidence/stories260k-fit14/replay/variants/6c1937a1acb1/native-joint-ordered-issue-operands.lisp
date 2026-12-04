; Assemble single operand witnesses without changing the original argument order.
(in-package "SV")

(include-book "native-ordinary-fetch-hold" :dir :fit14-issue-ordinary
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-v2" :dir :fit14-issue-special
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-issue-role-partition-p (roles)
  (if (endp roles)
      t
    (let ((bank (s14-role-name (car roles))))
      (and (cond ((s14-intake-ordinarily-signed-role-p bank)
                  (and (not (s14-special-fetch-role-p bank)) (not (eq bank :immediate))))
                 ((s14-special-fetch-role-p bank) (not (eq bank :immediate)))
                 (t (eq bank :immediate)))
           (s14-issue-role-partition-p (cdr roles))))))

(defun s14-issue-listed-role-partitions-p (n)
  (if (zp n)
      t
    (and (s14-issue-role-partition-p (cadr (nth (1- n) *s14-native-observer-roles*)))
         (s14-issue-listed-role-partitions-p (1- n)))))

(local
 (defthmd s14-issue-list-partition-at-a-smaller-pc
   (implies (and (natp n) (natp pc) (< pc n) (s14-issue-listed-role-partitions-p n))
            (s14-issue-role-partition-p (cadr (nth pc *s14-native-observer-roles*))))
   :hints (("Goal" :induct (s14-issue-listed-role-partitions-p n)
            :in-theory (e/d (s14-issue-listed-role-partitions-p) (s14-issue-role-partition-p)))
           ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(defthmd s14-every-fitted-issue-site-has-the-original-role-partition
  (implies (and (natp pc) (< pc 104))
           (s14-issue-role-partition-p (cadr (nth pc *s14-native-observer-roles*))))
  :hints (("Goal"
    :use ((:instance s14-issue-list-partition-at-a-smaller-pc (n 104)))
    :in-theory (union-theories '((:e s14-issue-listed-role-partitions-p) (:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; A literal or index role needs its exact packed value and the actual preedge
; index sample used by the observer. A constant role may compute independently of i.
(defund s14-issue-immediate-operand-p (role arg prior rx0 rx1 rx2)
  (b* ((issue (s14-intake-age-two-state prior rx0 rx1))
       (env (s14-public-native-base 1 rx2 issue))
       (pre (s14-public-native-pre issue 1 rx2))
       (payload (s14-fast-age-two-payload env))
       (index (s14-control-sample :i pre)))
    (and (equal (svex-eval (s14-fast-source-ready role) env) 1)
         (equal (s14-fast-role-value role payload) (cadr arg))
         (equal index (s14-fast-source-word "i" payload))
         (integerp (svex-eval (cadr role) (list (cons "ii" index)))))))

(defun s14-issue-exception-operand-checks-p (roles args pc prior rx0 rx1 rx2)
  (if (endp roles)
      t
    (let* ((role (car roles)) (bank (s14-role-name role)) (arg (car args)))
      (and (cond ((s14-intake-ordinarily-signed-role-p bank) t)
                 ((eq bank :immediate)
                  (s14-issue-immediate-operand-p role arg prior rx0 rx1 rx2))
                 (t (s14-special-sampled-role-checks-p bank arg pc prior rx0 rx1 rx2)))
           (s14-issue-exception-operand-checks-p (cdr roles) (cdr args) pc prior rx0 rx1 rx2)))))

(defthmd s14-issue-immediate-operand-supplies-its-two-singleton-contacts
  (b* ((issue (s14-intake-age-two-state prior rx0 rx1)))
    (implies (and (eq (s14-role-name role) :immediate)
                  (s14-issue-immediate-operand-p role arg prior rx0 rx1 rx2))
      (and (s14-fetch-history-intake-contacts-p (list role) (list arg)
             (s14-intake-ordered-rows pc prior rx0) prior rx0 rx1 rx2)
           (s14-short-issue-held-source-p role
             (s14-intake-history-addresses pc prior rx0 rx1)
             (s14-public-native-pre issue 1 rx2)
             (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-issue-immediate-operand-p
           s14-fetch-history-intake-contacts-p s14-short-issue-held-source-p
           (:e endp) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not-induct t)))

(local
 (defthmd s14-issue-exception-evidence-lifts-to-its-ordered-projection
   (let ((exceptions (s14-ordinary-fetch-exception-positions roles args)))
     (implies (and (s14-issue-role-partition-p roles)
                   (s14-issue-exception-operand-checks-p roles args pc prior rx0 rx1 rx2))
       (s14-special-and-other-role-contacts-p (strip-cars exceptions) (strip-cdrs exceptions)
          pc prior rx0 rx1 rx2)))
   :hints (("Goal"
     :induct (s14-issue-exception-operand-checks-p roles args pc prior rx0 rx1 rx2)
     :in-theory (union-theories '(s14-issue-exception-operand-checks-p s14-issue-role-partition-p
          s14-ordinary-fetch-exception-positions s14-special-and-other-role-contacts-p
          endp strip-cars strip-cdrs (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory)))
    ("Subgoal *1/2"
     :use ((:instance s14-issue-immediate-operand-supplies-its-two-singleton-contacts
              (role (car roles)) (arg (car args))))))))

(defthmd s14-issue-exception-operands-supply-their-ordered-intake-and-held-roles
  (b* ((exceptions (s14-ordinary-fetch-exception-positions roles args))
       (issue (s14-intake-age-two-state prior rx0 rx1)))
    (implies (and (s14-issue-role-partition-p roles)
                  (s14-issue-exception-operand-checks-p roles args pc prior rx0 rx1 rx2))
      (and (s14-fetch-history-intake-contacts-p (strip-cars exceptions) (strip-cdrs exceptions)
             (s14-intake-ordered-rows pc prior rx0) prior rx0 rx1 rx2)
           (s14-short-issue-held-sources-p (strip-cars exceptions)
             (s14-intake-history-addresses pc prior rx0 rx1)
             (s14-public-native-pre issue 1 rx2)
             (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))))
  :hints (("Goal"
    :use (s14-issue-exception-evidence-lifts-to-its-ordered-projection
          (:instance s14-checked-special-and-other-roles-form-the-full-intake-and-held-contact-lists
            (roles (strip-cars (s14-ordinary-fetch-exception-positions roles args)))
            (args (strip-cdrs (s14-ordinary-fetch-exception-positions roles args)))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

; Each original position compares its address and value to the selected row,
; when this phase reads the bank. Repeated roles each check the shared row.
(defun s14-issue-sampled-operand-rows-p (positions rows)
  (if (endp positions)
      t
    (and (s14-fetch-history-bank-provider-p (caar positions) (list (car positions)) rows)
         (s14-issue-sampled-operand-rows-p (cdr positions) rows))))

(local
 (defthmd s14-issue-sampled-operand-rows-supply-one-bank
   (implies (s14-issue-sampled-operand-rows-p positions rows)
            (s14-fetch-history-bank-provider-p bank positions rows))
   :hints (("Goal"
     :induct (len positions)
     :in-theory (union-theories '(s14-issue-sampled-operand-rows-p
          s14-fetch-history-bank-provider-p s14-fetch-history-bank-arguments
          s14-fetch-history-row-matches-arguments len endp
          (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))))))

(defthmd s14-issue-sampled-operand-rows-supply-the-bank-providers
  (implies (s14-issue-sampled-operand-rows-p positions rows)
           (s14-fetch-history-bank-providers-p banks positions rows))
  :hints (("Goal"
    :induct (len banks)
    :in-theory (union-theories '(s14-issue-sampled-operand-rows-supply-one-bank
         s14-fetch-history-bank-providers-p len endp)
      (theory 'minimal-theory)))))
