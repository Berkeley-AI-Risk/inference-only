(in-package "SV")

(include-book "native-iterative-writeback-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "ordinary-entry-fetch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-original-decode-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-tape-fetch-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil)
(local (acl2::set-slow-alist-action nil))

(defun s14-slow-issue-operands-are-addresses-or-literal-constants (args)
  (if (endp args) t
    (and (or (consp (car args)) (integerp (car args)))
         (s14-slow-issue-operands-are-addresses-or-literal-constants (cdr args)))))

(defun s14-slow-issue-checked-site-p (pc rootp)
  (let* ((template (nth pc *s14-pc-insns*))
         (op (if rootp :isqrt :div)))
    (and (natp pc) (< pc 104)
         (equal (s14-iterative-root-site-p pc) rootp)
         (equal (car template) op)
         (equal (len (cddr template)) (if rootp 1 2))
         (s14-scratch-address-uses-real-counters (cadr template))
         (s14-scratch-operands-use-real-counters (cddr template))
         (s14-slow-issue-operands-are-addresses-or-literal-constants (cddr template)))))

(defun s14-slow-issue-check-sites (sites rootp)
  (if (endp sites) t
    (and (s14-slow-issue-checked-site-p (car sites) rootp)
         (s14-slow-issue-check-sites (cdr sites) rootp))))

(local
 (defthmd s14-slow-issue-each-member-passes-site-check
   (implies (and (member-equal pc sites) (s14-slow-issue-check-sites sites rootp))
     (s14-slow-issue-checked-site-p pc rootp))
   :hints (("Goal" :induct (s14-slow-issue-check-sites sites rootp)
     :in-theory (union-theories '(s14-slow-issue-check-sites member-equal endp
                  (:e endp) car-cons cdr-cons)
                (theory 'minimal-theory))))))

(defthmd s14-slow-issue-all-twenty-sites-use-their-original-instruction-template
  (implies (and (booleanp rootp) (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*)))
    (s14-slow-issue-checked-site-p pc rootp))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use ((:instance s14-slow-issue-each-member-passes-site-check
                     (sites (if rootp *s14-root-sites* *s14-div-sites*))))
    :in-theory (union-theories '(booleanp (:e equal) (:e s14-slow-issue-check-sites))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-slow-issue-live-counter-values-agree
   (implies (and (s14-scratch-legal-counter x) (s14-scratch-two-counter-envs-match a b))
     (equal (nfix (acl2::tp-get x a)) (nfix (acl2::tp-get x b))))
   :hints (("Goal" :in-theory (e/d (s14-scratch-legal-counter s14-scratch-two-counter-envs-match)
                                    (acl2::tp-get nfix))))))

(local
 (defthmd s14-slow-issue-live-index-values-agree
   (implies (and (s14-scratch-index-uses-real-counters x) (s14-scratch-two-counter-envs-match a b))
     (equal (acl2::tp-index x a) (acl2::tp-index x b)))
   :hints (("Goal"
     :use (s14-slow-issue-live-counter-values-agree
           (:instance s14-slow-issue-live-counter-values-agree (x (cadr x)))
           (:instance s14-slow-issue-live-counter-values-agree (x (caddr x))))
     :in-theory (e/d (s14-scratch-index-uses-real-counters acl2::tp-index)
                  (s14-scratch-two-counter-envs-match s14-scratch-legal-counter acl2::tp-get nfix))
     :do-not-induct t))))

(local
 (defthmd s14-slow-issue-live-index-lists-agree
   (implies (and (s14-scratch-indices-use-real-counters xs) (s14-scratch-two-counter-envs-match a b))
     (equal (acl2::tp-indices xs a) (acl2::tp-indices xs b)))
   :hints (("Goal" :induct (len xs)
     :in-theory (union-theories '(acl2::tp-indices s14-scratch-indices-use-real-counters
                   s14-slow-issue-live-index-values-agree (:induction len) atom car-cons cdr-cons)
                 (theory 'minimal-theory))))))

(local
 (defthmd s14-slow-issue-live-addresses-agree
   (implies (and (s14-scratch-address-uses-real-counters x)
                 (s14-scratch-two-counter-envs-match a b))
     (equal (acl2::tp-address x a) (acl2::tp-address x b)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-address s14-scratch-address-uses-real-counters
                    s14-slow-issue-live-index-lists-agree)
                  (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-slow-issue-literal-operands-retain-their-addresses-and-values
   (implies (and (s14-scratch-operands-use-real-counters xs)
                 (s14-slow-issue-operands-are-addresses-or-literal-constants xs)
                 (s14-scratch-two-counter-envs-match a b))
     (equal (acl2::tp-args xs a ram rom tape) (acl2::tp-args xs b ram rom tape)))
   :hints (("Goal" :induct (len xs)
     :in-theory (union-theories '(acl2::tp-args s14-scratch-operands-use-real-counters
                s14-slow-issue-operands-are-addresses-or-literal-constants
                s14-slow-issue-live-addresses-agree acl2::tp-index (:induction len)
                atom endp car-cons cdr-cons)
               (theory 'minimal-theory))))))

(defun s14-slow-issue-reference-decode (pc i j k ell pos)
  (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                   (acl2::m5d-pc-index pc ell pos i j k)))

(local
 (defthmd s14-slow-issue-counter-lists-use-the-same-template
   (equal (s14-scratch-logical-counter-inputs (list pc i j k ell pos))
          (s14-entry-locals i j k ell pos))
   :hints (("Goal" :in-theory (enable s14-scratch-logical-counter-inputs s14-entry-locals)))))

(defthmd s14-slow-issue-original-decode-has-the-same-transaction-as-the-intake
  (let* ((ins (nth pc *s14-pc-insns*))
         (decoded (s14-slow-issue-reference-decode pc i j k ell pos))
         (local (s14-entry-locals i j k ell pos)))
    (implies (and (booleanp rootp) (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                  (acl2::m5d-live-coordinate-p pc 2 i j k ell pos limit))
      (equal (acl2::tp-transaction decoded ram rom tape)
             (acl2::tp-transaction (list ins local) ram rom tape))))
  :hints (("Goal"
    :use (s14-slow-issue-all-twenty-sites-use-their-original-instruction-template
          (:instance s14-literal-original-live-decode-matches-the-fitted-instruction-and-address-counters (age 2))
          (:instance s14-slow-issue-literal-operands-retain-their-addresses-and-values
                     (xs (cddr (nth pc *s14-pc-insns*)))
                     (a (s14-entry-locals i j k ell pos))
                     (b (cadr (s14-slow-issue-reference-decode pc i j k ell pos))))
          (:instance s14-slow-issue-live-addresses-agree
                     (x (cadr (nth pc *s14-pc-insns*)))
                     (a (s14-entry-locals i j k ell pos))
                     (b (cadr (s14-slow-issue-reference-decode pc i j k ell pos)))))
    :in-theory (union-theories '(s14-slow-issue-reference-decode
                  s14-slow-issue-counter-lists-use-the-same-template
                  s14-slow-issue-checked-site-p s14-scratch-operands-use-real-counters
                  acl2::tp-transaction
                  (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-slow-issue-cursor-aligned-p (pc i j k ell pos limit rom ref)
  (and (acl2::m5d-live-coordinate-p pc 2 i j k ell pos limit)
       (acl2::m5d-engine-valid rom ref)
       (equal (acl2::m5d-reference-cursor ref)
              (acl2::m5d-logical-cursor (list 1 0 pc 2 i j k ell pos limit)))))

(local
 (defthmd s14-slow-issue-live-age-two-has-the-retained-original-transaction
   (implies (and (acl2::m5d-engine-valid rom ref) (equal (acl2::tp-get :age ref) 2))
     (equal (acl2::tp-get :txn ref) (acl2::m5d-inflight rom ref)))
   :hints (("Goal" :in-theory (union-theories '(acl2::m5d-engine-valid (:e nfix) (:e zp) (:e equal))
                               (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-slow-issue-age-two-intake-uses-the-literal-tp-get-transaction
  (implies (and (booleanp rootp) (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                (s14-slow-issue-cursor-aligned-p pc i j k ell pos limit rom ref))
    (and (equal (acl2::tp-get :age ref) 2)
         (equal (acl2::tp-get :txn ref)
                (acl2::tp-transaction (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))
                  (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))))
  :hints (("Goal"
    :use ((:instance acl2::m5ds-the-live-pipeline-transaction-is-the-original-decoded-cursor-operation
                     (acl2::pc pc) (acl2::age 2) (acl2::i i) (acl2::j j) (acl2::k k)
                     (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::rom rom) (acl2::ref ref))
          s14-slow-issue-live-age-two-has-the-retained-original-transaction
          (:instance s14-slow-issue-original-decode-has-the-same-transaction-as-the-intake
                     (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-slow-issue-cursor-aligned-p s14-slow-issue-reference-decode
                    acl2::m5d-cursor-transaction (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
