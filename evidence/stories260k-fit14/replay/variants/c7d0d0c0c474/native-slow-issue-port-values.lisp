(in-package "SV")

(include-book "native-slow-issue-pin-equations" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defthmd s14-slow-issue-comparison-append
  (equal (s14-slow-issue-pairs-agree (append first rest) env)
         (and (s14-slow-issue-pairs-agree first env)
              (s14-slow-issue-pairs-agree rest env)))
  :hints (("Goal" :induct (append first rest)
    :in-theory (union-theories '(s14-slow-issue-pairs-agree binary-append endp
                  (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory)))))

(defun s14-slow-issue-fields-observed (fields terms prior rx)
  (if (endp fields) t
    (let* ((name (caar fields)) (postp (cdar fields))
           (snap (s14-slow-issue-snapshot postp prior rx))
           (env (s14-public-native-base 1 rx prior))
           (formal (s14-issued-pin-word name snap)))
      (and (equal (s14-issued-connected-word name snap) formal)
           (equal formal (s14-snapshot-classify-strobes (svex-eval (car terms) env)))
           (s14-slow-issue-fields-observed (cdr fields) (cdr terms) prior rx)))))

(local
 (defthmd s14-slow-issue-one-cataloged-word-is-the-compiled-sample
   (implies (and (bitp rx) (s14-slow-issue-pins-listed-p name postp width))
     (equal (s14-issued-connected-word name (s14-slow-issue-snapshot postp prior rx))
            (s14-snapshot-classify-strobes
              (svex-eval (s14-slow-issue-contact-term name postp)
                         (s14-public-native-base 1 rx prior)))))
   :hints (("Goal"
     :use s14-slow-issue-observed-word-is-its-compiled-contact-sample
     :in-theory (union-theories '(s14-slow-issue-pins-listed-p)
                  (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-slow-issue-matched-terms-are-the-literal-observer-fields
   (implies (and (bitp rx) (s14-slow-issue-field-catalog-p fields width)
                 (s14-slow-issue-pairs-agree (s14-slow-issue-port-comparisons fields terms)
                                            (s14-public-native-base 1 rx prior)))
     (s14-slow-issue-fields-observed fields terms prior rx))
   :hints (("Goal" :induct (s14-slow-issue-port-comparisons fields terms)
     :in-theory (union-theories '(s14-slow-issue-fields-observed s14-slow-issue-port-comparisons
                   s14-slow-issue-field-catalog-p s14-slow-issue-pairs-agree
                   s14-slow-issue-one-cataloged-word-is-the-compiled-sample
                   s14-issued-pin-word s14-slow-issue-name
                   endp (:e endp) car-cons cdr-cons)
                  (theory 'minimal-theory))))))

(defun s14-slow-issue-ports-observed (rows launch prior rx)
  (if (endp rows) t
    (let* ((row (car rows)) (word (nth (caddr row) launch))
           (expected (list word word (logmask (cadr row)) 0)))
      (and (s14-slow-issue-fields-observed (s14-slow-issue-field-list (car row)) expected prior rx)
           (s14-slow-issue-ports-observed (cdr rows) launch prior rx)))))

(local
 (defthmd s14-slow-issue-matched-groups-are-the-literal-observer-ports
   (implies (and (bitp rx) (s14-slow-issue-port-catalog-p rows)
                 (s14-slow-issue-pairs-agree (s14-slow-issue-group-comparisons rows launch)
                                            (s14-public-native-base 1 rx prior)))
     (s14-slow-issue-ports-observed rows launch prior rx))
   :hints (("Goal"
     :induct (s14-slow-issue-group-comparisons rows launch)
     :in-theory (union-theories '(s14-slow-issue-ports-observed s14-slow-issue-group-comparisons
                 s14-slow-issue-port-catalog-p s14-slow-issue-comparison-append
                 s14-slow-issue-matched-terms-are-the-literal-observer-fields
                 endp (:e endp) car-cons cdr-cons)
                (theory 'minimal-theory))))))

(defthmd s14-slow-issue-actual-d-q-ce-and-clear-match-the-selected-launch
  (let* ((loc (if rootp (list (car *s14-slow-issue-ports*)) (cdr *s14-slow-issue-ports*)))
         (env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (booleanp rootp)
                  (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1))
      (s14-slow-issue-ports-observed loc (s14-iterative-expected-launch-state rootp) prior rx)))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use ((:instance s14-slow-issue-all-fitted-comparisons-agree-on-the-launch
                     (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(booleanp s14-slow-issue-comparisons s14-slow-issue-comparison-append
                   s14-slow-issue-matched-groups-are-the-literal-observer-ports
                   (:e s14-slow-issue-port-catalog-p) (:e car) (:e cdr) (:e equal)
                   (:e binary-append) (:e cons) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-slow-issue-source-aliases-observed-p (name prior rx)
  (let* ((pre (s14-public-native-pre prior 1 rx))
         (formal (s14-issued-pin-word name pre)))
    (and (equal (s14-issued-connected-word name pre) formal)
         (equal (s14-issued-connected-word (s14-slow-issue-name "formal/sub-" name) pre) formal))))

(local
 (defthmd s14-slow-issue-source-pairs-are-observed-aliases
   (let* ((env (s14-public-native-base 1 rx prior))
          (formal (s14-slow-issue-name "formal/" name))
          (sub (s14-slow-issue-name "formal/sub-" name)))
     (implies (and (bitp rx) (s14-slow-issue-pins-listed-p name nil 64)
                   (s14-slow-issue-pins-listed-p formal nil 64)
                   (s14-slow-issue-pins-listed-p sub nil 64)
                   (s14-slow-issue-pairs-agree (s14-slow-issue-source-aliases name) env))
       (s14-slow-issue-source-aliases-observed-p name prior rx)))
   :hints (("Goal"
     :use ((:instance s14-slow-issue-one-cataloged-word-is-the-compiled-sample
                      (name (s14-slow-issue-name "formal/" name)) (postp nil) (width 64))
           (:instance s14-slow-issue-one-cataloged-word-is-the-compiled-sample
                      (name (s14-slow-issue-name "formal/sub-" name)) (postp nil) (width 64))
           (:instance s14-slow-issue-one-cataloged-word-is-the-compiled-sample
                      (postp nil) (width 64)))
     :in-theory (union-theories '(s14-slow-issue-source-aliases-observed-p s14-slow-issue-source-aliases
                   s14-slow-issue-snapshot s14-slow-issue-pairs-agree s14-issued-pin-word
                   s14-slow-issue-name
                   endp (:e endp) car-cons cdr-cons)
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-slow-issue-the-sampled-operand-pins-share-the-real-source-words
  (let* ((env (s14-public-native-base 1 rx prior))
         (pre (s14-public-native-pre prior 1 rx))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (svex-eval (s14-iterative-request-denominator) env)))
    (implies (and (bitp rx) (booleanp rootp)
                  (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1))
      (and (s14-slow-issue-source-aliases-observed-p "native-arg0" prior rx)
           (s14-slow-issue-source-aliases-observed-p "native-arg1" prior rx)
           (equal (s14-issued-pin-word "native-arg0" pre)
                  (s14-snapshot-classify-strobes x))
           (implies (not rootp)
             (equal (s14-issued-pin-word "native-arg1" pre)
                    (s14-snapshot-classify-strobes d))))))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use ((:instance s14-slow-issue-all-fitted-comparisons-agree-on-the-launch
                     (env (s14-public-native-base 1 rx prior)))
          (:instance s14-slow-issue-source-pairs-are-observed-aliases (name "native-arg0"))
          (:instance s14-slow-issue-source-pairs-are-observed-aliases (name "native-arg1"))
          (:instance s14-slow-issue-one-cataloged-word-is-the-compiled-sample
                     (name "formal/native-arg0") (postp nil) (width 64))
          (:instance s14-slow-issue-one-cataloged-word-is-the-compiled-sample
                     (name "formal/native-arg1") (postp nil) (width 64)))
    :in-theory (union-theories '(booleanp s14-slow-issue-comparisons s14-slow-issue-comparison-append
                   s14-slow-issue-pairs-agree s14-slow-issue-snapshot
                   s14-issued-pin-word (:e string-append) (:e s14-slow-issue-name)
                   (:e s14-slow-issue-pins-listed-p) (:e equal) (:e endp) (:e binary-append)
                   (:e car) (:e cdr) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
