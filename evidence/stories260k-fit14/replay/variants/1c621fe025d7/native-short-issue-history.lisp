(in-package "SV")

(include-book "native-effect-history-phases" :dir :fit14-v2 :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-short-issue" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The source provider binds the retained lane's actual signed or unsigned
; response to the reached age-two payload. Immediate roles have no lane.
(defun s14-short-issue-held-source-p (role addresses pre payload)
  (let* ((bank (s14-role-name role))
         (row (assoc-equal bank addresses))
         (lane (and row (nth (cadr row) acl2::*s14-native-event-lanes*))))
    (if (eq bank :immediate)
        (and (equal (s14-control-sample :i pre) (s14-fast-source-word "i" payload))
             (integerp (svex-eval (cadr role) (list (cons "ii" (s14-control-sample :i pre))))))
      (and lane
           (equal (s14-lane-word lane nil pre) (s14-fast-role-value role payload))))))

(defun s14-short-issue-held-sources-p (roles addresses pre payload)
  (if (endp roles) t
    (and (s14-short-issue-held-source-p (car roles) addresses pre payload)
         (s14-short-issue-held-sources-p (cdr roles) addresses pre payload))))

(local
 (defthmd s14-short-issue-keep-the-first-fitted-address
   (implies bank
     (equal (assoc-equal bank (s14-address-history rows))
            (let ((row (assoc-equal bank rows)))
              (if row (take 3 row) nil))))
   :hints (("Goal" :induct (s14-address-history rows)
     :in-theory (enable s14-address-history assoc-equal take)))))

(local
 (defthmd s14-short-issue-associate-the-earliest-row
   (implies bank
     (equal (assoc-equal bank (append reads0 reads1))
            (or (assoc-equal bank reads0) (assoc-equal bank reads1))))
   :hints (("Goal" :induct (len reads0)
     :in-theory (enable assoc-equal binary-append)))))

(defthmd s14-short-issue-keep-address-from-the-earliest-read
   (implies bank
     (equal (assoc-equal bank (append (s14-address-history reads0) (s14-address-history reads1)))
            (let ((row (or (assoc-equal bank reads0) (assoc-equal bank reads1))))
              (if row (take 3 row) nil))))
   :hints (("Goal"
     :in-theory (enable s14-short-issue-keep-the-first-fitted-address s14-short-issue-associate-the-earliest-row)
     :do-not-induct t)))

(local
 (defthmd s14-short-issue-one-intake-role-has-a-named-bank
   (implies (s14-intake-argument-p role arg reads0 reads1 prior rx0 rx1 rx2)
            (s14-role-name role))
   :hints (("Goal" :cases ((equal (s14-role-name role) nil))
     :in-theory (union-theories '(s14-intake-argument-p s14-intake-ordinarily-signed-role-p
       s14-intake-special-source-p member-equal (:e equal) (:e symbolp)
       (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-short-issue-packed-immediate-uses-the-sampled-index
   (implies (and (eq (s14-role-name role) :immediate)
                 (equal index (s14-fast-source-word "i" payload)))
     (equal (logext 64 (svex-eval (cadr role) (list (cons "ii" index))))
            (s14-fast-role-value role payload)))
   :hints (("Goal" :in-theory
     (union-theories '(s14-fast-role-value (:e assoc-equal))
                     (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-short-issue-address-and-value-make-the-original-pair
   (implies (and (consp arg) (consp (cdr arg)) (not (cddr arg)))
            (equal (list (car arg) (cadr arg)) arg))
   :hints (("Goal" :do-not-induct t))))

(local
 (defthmd s14-short-issue-observer-reconstructs-one-argument
   (let ((addresses (append (s14-address-history reads0) (s14-address-history reads1))))
     (implies (and (s14-intake-argument-p role argument reads0 reads1 prior rx0 rx1 rx2)
                   (consp argument) (consp (cdr argument)) (not (cddr argument))
                   (s14-short-issue-held-source-p role addresses pre payload)
                   (equal (s14-fast-role-value role payload) (cadr argument)))
       (equal (car (s14-observed-issue-args (list role) addresses (s14-control-sample :i pre) pre))
              argument)))
   :hints (("Goal"
     :use ((:instance s14-short-issue-one-intake-role-has-a-named-bank (arg argument))
           (:instance s14-short-issue-packed-immediate-uses-the-sampled-index
                      (index (s14-control-sample :i pre))))
     :in-theory (union-theories '(s14-intake-argument-p s14-short-issue-held-source-p
       s14-short-issue-keep-address-from-the-earliest-read s14-observed-issue-args
       acl2::nth-of-take (:e nfix) (:e <)
       s14-short-issue-address-and-value-make-the-original-pair
       car-cons cdr-cons (:e endp) (:e equal) (:e not))
       (theory 'minimal-theory))
     :do-not '(preprocess)
     :do-not-induct t))))

(local
 (defthmd s14-short-issue-observer-wraps-one-role-at-a-time
   (equal (s14-observed-issue-args (cons role roles) addresses i pre)
          (cons (car (s14-observed-issue-args (list role) addresses i pre))
                (s14-observed-issue-args roles addresses i pre)))
   :hints (("Goal" :in-theory (enable s14-observed-issue-args)))))

(local
 (defthmd s14-short-issue-observer-reconstructs-each-address-and-value
   (let ((addresses (append (s14-address-history reads0) (s14-address-history reads1))))
     (implies (and (s14-intake-arguments-p roles args reads0 reads1 prior rx0 rx1 rx2)
                   (s14-short-issue-argument-list-p args)
                   (s14-short-issue-held-sources-p roles addresses pre payload)
                   (equal (s14-fast-role-values roles payload) (s14-intake-argument-values args)))
       (equal (s14-observed-issue-args roles addresses (s14-control-sample :i pre) pre) args)))
   :hints (("Goal" :induct (s14-intake-arguments-p roles args reads0 reads1 prior rx0 rx1 rx2)
     :in-theory (union-theories '(s14-intake-arguments-p s14-short-issue-argument-list-p
       s14-short-issue-held-sources-p s14-intake-argument-values s14-fast-role-values
       (:induction s14-intake-arguments-p) endp car-cons cdr-cons
       acl2::cons-car-cdr acl2::cons-equal)
       (theory 'minimal-theory)))
     ("Subgoal *1/2"
      :use ((:instance s14-short-issue-observer-reconstructs-one-argument
               (role (car roles)) (argument (car args)))
            (:instance s14-short-issue-observer-wraps-one-role-at-a-time
               (role (car roles)) (roles (cdr roles))
               (addresses (append (s14-address-history reads0) (s14-address-history reads1)))
               (i (s14-control-sample :i pre)))))
     ("Subgoal *1/1" :expand ((s14-observed-issue-args roles
       (append (s14-address-history reads0) (s14-address-history reads1))
       (s14-control-sample :i pre) pre))))))

(defthmd s14-short-issue-retained-addresses-and-held-sources-reconstruct-the-original-arguments
  (let* ((issue (s14-intake-age-two-state prior rx0 rx1))
         (pre (s14-public-native-pre issue 1 rx2))
         (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue)))
         (roles (cadr (nth pc *s14-native-observer-roles*)))
         (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
         (args (cadr (acl2::tp-transaction decoded ram rom tape))))
    (implies (and (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape)
                  (s14-short-issue-argument-list-p args)
                  (equal (cadr ghost) (s14-intake-history-addresses pc prior rx0 rx1))
                  (s14-short-issue-held-sources-p roles (cadr ghost) pre payload))
      (equal (s14-issue-previous-fetch-arguments pc pre ghost) args)))
  :hints (("Goal"
    :use (s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
          (:instance s14-short-issue-observer-reconstructs-each-address-and-value
             (roles (cadr (nth pc *s14-native-observer-roles*)))
             (args (cadr (acl2::tp-transaction
               (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)) ram rom tape)))
             (reads0 (s14-intake-ordered-rows pc prior rx0))
             (reads1 (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1))
             (pre (s14-public-native-pre (s14-intake-age-two-state prior rx0 rx1) 1 rx2))
             (payload (s14-fast-age-two-payload
                         (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))))
    :in-theory (union-theories '(s14-intake-transaction-prefix-p s14-intake-history-addresses
      s14-issue-previous-fetch-arguments) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-short-issue-original-transaction-keeps-the-instruction-opcode
   (equal (car (acl2::tp-transaction decoded ram rom tape)) (caar decoded))
   :hints (("Goal" :in-theory
     (union-theories '(acl2::tp-transaction car-cons cdr-cons)
                     (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-short-issue-the-two-fetches-retain-the-actual-issue-pc
   (implies (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape)
            (equal (nth 2 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))) pc))
   :hints (("Goal"
     :use (s14-intake-legal-released-prefix-reaches-the-actual-issue-view)
     :in-theory (union-theories '(s14-intake-transaction-prefix-p nth endp
       (:e nth) (:e endp) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-short-issue-approved-engine-is-ready-at-age-two
   (implies (member-equal (s14-ordinary-approved-engine pc) '(:fast :general :trained))
            (s14-phase-slow-ready-p pc prior rx))
   :hints (("Goal"
     :in-theory (union-theories '(s14-phase-slow-ready-p member-equal endp
       (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-short-issue-fitting-arguments-are-ordered-pairs
   (implies (s14-short-issue-arguments-fit-p class op args)
            (s14-short-issue-argument-list-p args))
   :hints (("Goal" :in-theory (enable s14-short-issue-arguments-fit-p)))))

(defthmd s14-short-issue-original-transaction-provides-effect-history-issue-ready
  (let* ((issue (s14-intake-age-two-state prior rx0 rx1))
         (env (s14-public-native-base 1 rx2 issue))
         (pre (s14-public-native-pre issue 1 rx2))
         (payload (s14-fast-age-two-payload env))
         (roles (cadr (nth pc *s14-native-observer-roles*)))
         (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
         (txn (acl2::tp-get :txn ref)))
    (implies (and (member-equal pc *s14-short-issue-sites*)
                  (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape)
                  (equal txn (acl2::tp-transaction decoded ram rom tape))
                  (equal (cadr ghost) (s14-intake-history-addresses pc prior rx0 rx1))
                  (s14-short-issue-held-sources-p roles (cadr ghost) pre payload)
                  (equal (svex-eval (s14-short-issue-live-guard pc) env) 1)
                  (s14-physical-issue-source-domain pc payload)
                  (s14-short-issue-arguments-fit-p (s14-ordinary-approved-engine pc)
                                                   (s14-issue-fitted-code pc) (cadr txn))
                  (equal (s14-issue-destination-address-from-the-port pc pre) (nth 2 txn)))
      (s14-effect-history-issue-ready issue rx2 ghost ref)))
  :hints (("Goal"
    :use (s14-short-issue-after-the-two-fetches-consumes-the-original-transaction
          s14-short-issue-retained-addresses-and-held-sources-reconstruct-the-original-arguments
          s14-short-issue-sites-use-the-original-operation-and-class
          s14-short-issue-the-two-fetches-retain-the-actual-issue-pc
          (:instance s14-short-issue-approved-engine-is-ready-at-age-two
                     (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
          (:instance s14-short-issue-fitting-arguments-are-ordered-pairs
                     (class (s14-ordinary-approved-engine pc)) (op (s14-issue-fitted-code pc))
                     (args (cadr (acl2::tp-get :txn ref))))
          (:instance s14-short-issue-original-transaction-keeps-the-instruction-opcode
                     (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))))
    :in-theory (union-theories '(s14-effect-history-issue-ready car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-short-issue-ready-matches-the-selected-v2-record
  (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (actual (cadr (mv-nth 0 (s14-physical-record pre post edge ghost))))
         (expected (mv-nth 1 (acl2::tp-cycle (list 1 rx) edge rom ref))))
    (implies (and (member-equal pc *s14-short-issue-sites*)
                  (s14-issue-native-m1-site-clock-p ref pc prior rx)
                  (equal (nfix (acl2::tp-get :age ref)) 2)
                  (equal (car ghost) (acl2::tp-get :owner ref))
                  (s14-effect-history-issue-ready prior rx ghost ref))
      (acl2::tp-v2-effects-okp expected actual)))
  :hints (("Goal"
    :use ((:instance s14-issue-original-m1v2-comparison-at-every-site-exposes-the-actual-source-and-consumer-operand-obligations
             (s ref) (pc (nth 2 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-effect-history-issue-ready mv-nth
      (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
