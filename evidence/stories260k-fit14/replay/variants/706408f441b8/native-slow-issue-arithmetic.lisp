(in-package "SV")

(include-book "native-slow-issue-port-values" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "divider-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local (fgl::def-fgl-thm s14-slow-issue-launch-sign-and-wrapped-magnitude
  (implies (unsigned-byte-p 64 x)
    (equal (loghead 64 (if (< (logext 64 x) 0) (- x) x)) (s14-div-magnitude x)))
  :rule-classes (:rewrite)))

(local (defthmd s14-slow-issue-evaluate-unsigned-piece
  (implies (and (natp width) (integerp (svex-eval term env)))
    (equal (svex-eval (s14-public-limit-term width term) env)
           (loghead width (svex-eval term env))))
  :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply
      svex-kind svex-quote->val 4vec-concat 4vec 4vec->upper 4vec->lower
      2vec-p 2vec->val bitops::logapp-of-j-0) (loghead))))))

(local (defthmd s14-slow-issue-binary-launch-operation-evals
  (and (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call 'signx (list 64 x)) env) (logext 64 (svex-eval x env))))
       (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call '< (list x 0)) env) (if (< (svex-eval x env) 0) -1 0)))
       (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call 'b- (list 0 x)) env) (- (svex-eval x env)))))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-sign-ext 4vec-<
      4vec-minus 2vec-p 2vec->val 4vec 4vec-p 4vec->upper 4vec->lower bool->vec)
      (logext))))))

(local (defthmd s14-slow-issue-binary-launch-arguments-stay-numeric
  (and (implies (unsigned-byte-p 45 x) (and (integerp x) (equal (loghead 46 x) x)))
       (implies (unsigned-byte-p 64 x) (integerp x))
       (integerp (logext 64 x))
       (implies (integerp x) (integerp (- x))))))

(defthmd s14-slow-issue-launched-fields-are-the-signed-divider-or-unsigned-root-request
  (let ((x (svex-eval (s14-iterative-request-numerator) env))
        (d (svex-eval (s14-iterative-request-denominator) env)))
    (implies (and (booleanp rootp) (unsigned-byte-p (if rootp 45 64) x)
                  (or rootp (and (unsigned-byte-p 64 d) (posp d))))
      (equal (svexlist-eval (s14-iterative-expected-launch-state rootp) env)
             (if rootp (list 1 0 x 0 0 0 0)
               (list 1 0 (if (< (logext 64 x) 0) 1 0) 0 d (s14-div-magnitude x) 0 0 0 0 0)))))
  :hints (("Goal"
    :cases ((equal rootp t)
            (< (logext 64 (svex-eval (s14-iterative-request-numerator) env)) 0))
    :use ((:instance s14-slow-issue-launch-sign-and-wrapped-magnitude
                     (x (svex-eval (s14-iterative-request-numerator) env))))
    :in-theory (union-theories '(s14-iterative-expected-launch-state s14-slow-issue-evaluate-unsigned-piece
           s14-slow-issue-binary-launch-operation-evals s14-arithmetic-eval-case-equal
           s14-arithmetic-eval-case-select s14-slow-issue-binary-launch-arguments-stay-numeric
           svexlist-eval svexlist-eval-of-cons svex-eval-of-quoted booleanp bitp posp
           (:e natp) (:e equal) (:e integerp) (:e svex-kind) (:e svex-quote->val)
           (:e endp) car-cons cdr-cons)
         (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-slow-issue-return-magnitude-and-sign-recover-the-full-signed-numerator
  (implies (signed-byte-p 64 a)
    (let* ((x (loghead 64 a)) (n (logext 64 x))
           (m (s14-div-magnitude x)) (sign (if (< n 0) 1 0)))
      (and (equal n a)
           (natp m)
           (equal (if (equal sign 1) (- m) m) a))))
  :hints (("Goal"
    :use ((:instance bitops::cancel-loghead-under-logext (m 64) (n 64) (x a))
          (:instance acl2::loghead-identity (size 64) (i (abs a))))
    :in-theory (e/d (s14-div-magnitude signed-byte-p unsigned-byte-p integer-range-p abs)
                 (bitops::cancel-loghead-under-logext acl2::loghead-identity loghead logext))
    :do-not-induct t)))

(local
 (defthmd s14-slow-issue-ce-lanes-are-the-full-width-mask
   (implies (natp width)
     (equal (1- (ash 1 width)) (logmask width)))
   :hints (("Goal" :in-theory (enable logmask acl2::expt2 bitops::expt-2-is-ash)))))

(local
 (defthmd s14-slow-issue-cataloged-field-match-clears-the-slow-pin-checker
   (let* ((env (s14-public-native-base 1 rx prior))
          (word (svex-eval term env)))
     (implies (and (natp word) (posp width)
                   (s14-slow-issue-fields-observed
                     (s14-slow-issue-field-list base) (list term term (logmask width) 0) prior rx))
       (not (s14-slow-pin-field-good base width word
               (s14-public-native-pre prior 1 rx) (s14-public-native-post prior 1 rx)))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-slow-issue-fields-observed s14-slow-issue-field-list
                   s14-slow-issue-snapshot s14-slow-issue-name
                   s14-slow-pin-field-good s14-check-terminal-aliases s14-issued-field
                   s14-snapshot-classify-strobes s14-slow-issue-eval-integer
                   s14-slow-issue-ce-lanes-are-the-full-width-mask
                   (:type-prescription acl2::logmask-type) natp posp (:e equal) (:e endp)
                   (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted
                   (:e binary-append) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-slow-issue-evaluation-commutes-with-list-position
   (implies (and (natp index) (< index (len terms)))
     (equal (svex-eval (nth index terms) env) (nth index (svexlist-eval terms env))))
   :hints (("Goal" :induct (nth index terms)
     :in-theory (enable svexlist-eval nth)))))

(local
 (defthmd s14-slow-issue-select-a-word-of-the-known-launch-values
   (implies (and (booleanp rootp) (natp n) (< n (if rootp 7 11)))
     (equal (svex-eval (nth n (s14-iterative-expected-launch-state rootp)) env)
            (nth n (svexlist-eval (s14-iterative-expected-launch-state rootp) env))))
   :hints (("Goal"
     :cases ((equal rootp t))
     :use ((:instance s14-slow-issue-evaluation-commutes-with-list-position
                     (index n) (terms (s14-iterative-expected-launch-state rootp))))
     :in-theory (union-theories '(booleanp s14-iterative-expected-launch-state len (:e len)
                   (:e equal) (:e endp) (:e binary-+) car-cons cdr-cons)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-slow-issue-a-listed-port-has-its-four-sampled-fields
   (implies (and (member-equal (list base width index) rows)
                 (s14-slow-issue-ports-observed rows launch prior rx))
     (s14-slow-issue-fields-observed
       (s14-slow-issue-field-list base)
       (list (nth index launch) (nth index launch) (logmask width) 0) prior rx))
   :hints (("Goal" :induct (s14-slow-issue-ports-observed rows launch prior rx)
     :in-theory (union-theories '(s14-slow-issue-ports-observed member-equal endp
                   (:e endp) (:e nth) car-cons cdr-cons)
                 (theory 'minimal-theory))))))

(local
 (defthmd s14-slow-issue-known-port-word-clears-the-checker-and-matches-d-and-q
   (let* ((term (nth index launch))
          (pre (s14-public-native-pre prior 1 rx))
          (post (s14-public-native-post prior 1 rx))
          (word (svex-eval term (s14-public-native-base 1 rx prior))))
     (implies (and (natp word) (posp width)
                   (member-equal (list base width index) rows)
                   (s14-slow-issue-ports-observed rows launch prior rx))
       (and (equal (s14-issued-pin-word (s14-slow-issue-name base "/D") pre) word)
            (equal (s14-issued-pin-word (s14-slow-issue-name base "/Q") post) word)
            (not (s14-slow-pin-field-good base width word pre post)))))
   :hints (("Goal"
     :use (s14-slow-issue-a-listed-port-has-its-four-sampled-fields
           (:instance s14-slow-issue-cataloged-field-match-clears-the-slow-pin-checker
                      (term (nth index launch))))
     :in-theory (union-theories '(s14-slow-issue-fields-observed s14-slow-issue-field-list
                   s14-slow-issue-snapshot s14-snapshot-classify-strobes
                   (:e endp) car-cons cdr-cons)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-slow-issue-cataloged-root-port-delivers-the-unsigned-45-bit-radicand
  (let* ((env (s14-public-native-base 1 rx prior))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (x (svex-eval (s14-iterative-request-numerator) env)))
    (implies (and (bitp rx) (member-equal pc *s14-root-sites*)
                  (equal (svex-eval (s14-iterative-writeback-guard pc t :launch) env) 1)
                  (unsigned-byte-p 45 x))
      (and (equal (s14-issued-pin-word "root/radicand_shift_q/D" pre) x)
           (equal (s14-issued-pin-word "root/radicand_shift_q/Q" post) x)
           (not (s14-slow-pin-field-good "root/radicand_shift_q" 46 x pre post)))))
  :hints (("Goal"
    :use ((:instance s14-slow-issue-actual-d-q-ce-and-clear-match-the-selected-launch (rootp t))
          (:instance s14-slow-issue-launched-fields-are-the-signed-divider-or-unsigned-root-request
                     (rootp t) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-slow-issue-known-port-word-clears-the-checker-and-matches-d-and-q
                     (base "root/radicand_shift_q") (width 46) (index 2)
                     (rows (list (car *s14-slow-issue-ports*)))
                     (launch (s14-iterative-expected-launch-state t))))
    :in-theory (union-theories '(s14-slow-issue-select-a-word-of-the-known-launch-values
                  unsigned-byte-p integer-range-p natp
                  nth (:e zp) (:e binary-+) (:e booleanp) (:e member-equal)
                  (:e s14-slow-issue-name) (:e posp) (:e natp) (:e <) (:e expt)
                  (:e equal) (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-slow-issue-cataloged-divider-ports-deliver-magnitude-sign-positive-divisor-and-zero
  (let* ((env (s14-public-native-base 1 rx prior))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (svex-eval (s14-iterative-request-denominator) env))
         (m (s14-div-magnitude x))
         (sign (if (< (logext 64 x) 0) 1 0)))
    (implies (and (bitp rx) (member-equal pc *s14-div-sites*)
                  (equal (svex-eval (s14-iterative-writeback-guard pc nil :launch) env) 1)
                  (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d))
      (and (equal (s14-issued-pin-word "divider/dividend_shift_q/D" pre) m)
           (equal (s14-issued-pin-word "divider/divisor_q/D" pre) d)
           (equal (s14-issued-pin-word "divider/negative_q/D" pre) sign)
           (equal (s14-issued-pin-word "divider/divide_by_zero_q/D" pre) 0)
           (not (s14-slow-pin-field-good "divider/dividend_shift_q" 64 m pre post))
           (not (s14-slow-pin-field-good "divider/divisor_q" 64 d pre post))
           (not (s14-slow-pin-field-good "divider/negative_q" 1 sign pre post))
           (not (s14-slow-pin-field-good "divider/divide_by_zero_q" 1 0 pre post)))))
  :hints (("Goal"
    :use ((:instance s14-slow-issue-actual-d-q-ce-and-clear-match-the-selected-launch (rootp nil))
          (:instance s14-slow-issue-launched-fields-are-the-signed-divider-or-unsigned-root-request
                     (rootp nil) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-slow-issue-known-port-word-clears-the-checker-and-matches-d-and-q
                     (base "divider/dividend_shift_q") (width 64) (index 5)
                     (rows (cdr *s14-slow-issue-ports*))
                     (launch (s14-iterative-expected-launch-state nil)))
          (:instance s14-slow-issue-known-port-word-clears-the-checker-and-matches-d-and-q
                     (base "divider/divisor_q") (width 64) (index 4)
                     (rows (cdr *s14-slow-issue-ports*))
                     (launch (s14-iterative-expected-launch-state nil)))
          (:instance s14-slow-issue-known-port-word-clears-the-checker-and-matches-d-and-q
                     (base "divider/negative_q") (width 1) (index 2)
                     (rows (cdr *s14-slow-issue-ports*))
                     (launch (s14-iterative-expected-launch-state nil)))
          (:instance s14-slow-issue-known-port-word-clears-the-checker-and-matches-d-and-q
                     (base "divider/divide_by_zero_q") (width 1) (index 3)
                     (rows (cdr *s14-slow-issue-ports*))
                     (launch (s14-iterative-expected-launch-state nil))))
    :in-theory (union-theories '(s14-slow-issue-select-a-word-of-the-known-launch-values
                  unsigned-byte-p integer-range-p natp posp
                  s14-div-magnitude (:type-prescription acl2::loghead-type)
                  nth (:e zp) (:e binary-+) (:e booleanp) (:e member-equal)
                  (:e s14-slow-issue-name) (:e posp) (:e natp) (:e <) (:e expt)
                  (:e equal) (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
