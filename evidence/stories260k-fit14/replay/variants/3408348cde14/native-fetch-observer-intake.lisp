(in-package "SV")

(include-book "native-fetch-observer-original"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The data provider verifies the actual retained contact for each selected
; bank. Fetch addresses and post-edge words are joined separately below.
(defun s14-fetch-history-intake-contacts-p (roles args reads0 prior rx0 rx1 rx2)
  (if (endp roles)
      t
    (let* ((role (car roles))
           (bank (s14-role-name role))
           (phase (if (assoc-eq bank reads0) 0 1))
           (value (cadar args))
           (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
      (and (cond ((eq bank :immediate)
                  (and (equal (svex-eval (s14-fast-source-ready role) env) 1)
                       (equal (s14-fast-role-value role (s14-fast-age-two-payload env)) value)))
                 ((s14-intake-ordinarily-signed-role-p bank)
                  (s14-intake-ordinary-argument-p bank phase prior rx0 rx1 value))
                 (t (s14-intake-special-source-p bank phase prior rx0 rx1 rx2 value)))
           (s14-fetch-history-intake-contacts-p (cdr roles) (cdr args) reads0 prior rx0 rx1 rx2)))))

(defun s14-fetch-history-roles-have-read-or-immediate-p (roles reads0 reads1)
  (if (endp roles)
      t
    (let ((bank (s14-role-name (car roles))))
      (and (symbolp bank)
           (or (eq bank :immediate) (assoc-eq bank reads0) (assoc-eq bank reads1))
           (s14-fetch-history-roles-have-read-or-immediate-p (cdr roles) reads0 reads1)))))

(local
 (defthmd s14-fetch-history-argument-from-the-captured-bank
   (let* ((bank (s14-role-name (car roles)))
          (positions (s14-fetch-history-positions roles args))
          (row (assoc-eq bank rows)))
     (implies (and (consp roles) row
                   (member-equal bank banks)
                   (s14-fetch-history-bank-providers-p banks positions rows))
              (and (equal (nth 2 row) (caar args))
                   (equal (nth 3 row) (cadar args)))))
   :hints (("Goal"
            :use ((:instance s14-fetch-history-provider-lookup
                     (bank (s14-role-name (car roles)))
                     (positions (s14-fetch-history-positions roles args)))
                  (:instance s14-fetch-history-head-position-matches-its-bank-provider
                     (bank (s14-role-name (car roles))) (arg (car args))
                     (positions (s14-fetch-history-positions (cdr roles) (cdr args)))))
            :in-theory (e/d (s14-fetch-history-positions acons)
                             (s14-fetch-history-bank-providers-p s14-fetch-history-bank-provider-p
                              s14-fetch-history-bank-arguments s14-role-name assoc-equal nth))
            :do-not-induct t))))

(defthmd s14-fetch-history-read-rows-and-held-contacts-supply-all-original-arguments
  (let ((positions (s14-fetch-history-positions roles args)))
    (implies (and (s14-fetch-history-argument-shape-p roles args)
                  (subsetp-equal (s14-role-names roles) banks)
                  (s14-fetch-history-roles-have-read-or-immediate-p roles reads0 reads1)
                  (s14-fetch-history-bank-providers-p banks positions reads0)
                  (s14-fetch-history-bank-providers-p banks positions reads1)
                  (s14-fetch-history-intake-contacts-p roles args reads0 prior rx0 rx1 rx2))
      (s14-intake-arguments-p roles args reads0 reads1 prior rx0 rx1 rx2)))
  :hints (("Goal" :induct (s14-fetch-history-positions roles args)
           :in-theory (union-theories '(s14-fetch-history-argument-shape-p
                             s14-fetch-history-roles-have-read-or-immediate-p
                             s14-fetch-history-intake-contacts-p
                             s14-fetch-history-positions s14-role-names
                             s14-intake-arguments-p s14-intake-argument-p acons
                             acl2::subsetp-of-cons endp (:e endp) (:e equal) car-cons cdr-cons)
                            (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s14-fetch-history-argument-from-the-captured-bank (rows reads0))
                 (:instance s14-fetch-history-argument-from-the-captured-bank (rows reads1))
                 (:instance s14-fetch-history-bank-providers-drop-the-first-position
                   (position (cons (s14-role-name (car roles)) (car args)))
                   (positions (s14-fetch-history-positions (cdr roles) (cdr args))) (rows reads0))
                 (:instance s14-fetch-history-bank-providers-drop-the-first-position
                   (position (cons (s14-role-name (car roles)) (car args)))
                   (positions (s14-fetch-history-positions (cdr roles) (cdr args))) (rows reads1))))))

(defthmd s14-fetch-history-exact-transaction-prefix-for-the-retained-original-arguments
  (b* ((roles (cadr (nth pc *s14-native-observer-roles*)))
       (middle (s14-public-native-high prior 1 rx0))
       (reads0 (s14-intake-ordered-rows pc prior rx0))
       (reads1 (s14-intake-ordered-rows pc middle rx1))
       (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos) ram rom tape))
       (args (cadr tx))
       (positions (s14-fetch-history-positions roles args)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (natp pc) (< pc 104)
                  (s14-fetch-history-roles-have-read-or-immediate-p roles reads0 reads1)
                  (s14-fetch-history-bank-providers-p *s14-fetch-history-banks* positions reads0)
                  (s14-fetch-history-bank-providers-p *s14-fetch-history-banks* positions reads1)
                  (s14-fetch-history-intake-contacts-p roles args reads0 prior rx0 rx1 rx2))
      (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape)))
  :hints (("Goal"
           :use (s14-fetch-history-every-observed-site-has-its-exact-literal-roles
                 s14-fetch-history-original-arguments-have-the-observed-positional-shape
                 (:instance s14-fetch-history-read-rows-and-held-contacts-supply-all-original-arguments
                   (roles (cadr (nth pc *s14-native-observer-roles*)))
                   (args (cadr (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos) ram rom tape)))
                   (reads0 (s14-intake-ordered-rows pc prior rx0))
                   (reads1 (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1))
                   (banks *s14-fetch-history-banks*)))
           :in-theory (union-theories '(s14-intake-transaction-prefix-p s14-selected-entry-decoded-op)
                                       (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-history-age-two-transaction-is-the-actual-original-slot
  (b* ((rom (acl2::stories260k-fixed-rom))
       (middle (s14-public-native-high prior 1 rx0))
       ((mv ref1 & &) (acl2::tp-cycle (list 1 rx0) edge rom ref))
       ((mv ref2 & &) (acl2::tp-cycle (list 1 rx1) (1+ edge) rom ref1))
       ((mv & gh1) (s14-fetch-observer-rise prior rx0 edge ghost))
       ((mv & gh2) (s14-fetch-observer-rise middle rx1 (1+ edge) gh1))
       (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
             (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (equal (car ghost) (acl2::tp-get :owner ref))
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1))
      (and (equal (acl2::tp-get :age ref2) 2)
           (equal (acl2::tp-get :txn ref2) tx)
           (equal (cadr (acl2::tp-get :txn ref2)) (cadr tx))
           (equal (acl2::tp-get :owner ref2) (car gh2))
           (equal gh2 (list (car ghost) (s14-intake-history-addresses pc prior rx0 rx1))))))
  :hints (("Goal"
           :use (s14-fetch-history-aligned-phase-has-the-literal-template-transaction
                 (:instance s14-fetch-two-literal-clocks-retain-the-original-issued-transaction
                   (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s14-intake-prefix-p nth (:e zp) (:e binary-+)
                                        (:e nfix) car-cons cdr-cons)
                                       (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
