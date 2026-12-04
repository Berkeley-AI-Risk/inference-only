(in-package "SV")

(include-book "native-slow-issue-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-slow-issue-intake" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-iterative-windows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defun s14-slow-issue-arguments (rootp a-address a b-address b)
  (if rootp (list (list a-address a))
    (list (list a-address a) (list b-address b))))

(defund s14-slow-issue-original-input-domain-p (rootp a b)
  (if rootp (unsigned-byte-p 45 a)
    (and (signed-byte-p 64 a) (unsigned-byte-p 64 b))))

(defund s14-slow-issue-selected-denominator-positive-p (prior rx)
  (posp (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 rx prior))))

(defthmd s14-slow-issue-request-values-have-the-fitted-input-widths
  (implies (and (booleanp rootp)
                (s14-slow-issue-original-input-domain-p rootp a b)
                (equal x (loghead 64 a))
                (implies (not rootp) (equal d (loghead 64 b))))
    (and (unsigned-byte-p (if rootp 45 64) x)
         (if rootp (equal x a)
           (and (unsigned-byte-p 64 d)
                (equal d b) (equal (logext 64 a) a)))))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use ((:instance bitops::unsigned-byte-p-incr (bitops::a 45) (bitops::b 64) (bitops::x a))
          (:instance bitops::unsigned-byte-p-of-loghead (bitops::size 64) (bitops::size1 64) (bitops::i a))
          (:instance acl2::loghead-identity (size 64) (i a))
          (:instance acl2::loghead-identity (size 64) (i b))
          (:instance acl2::logext-identity (size 64) (i a)))
    :in-theory (union-theories '(booleanp s14-slow-issue-original-input-domain-p
                  (:e nfix) (:e natp) (:e <) (:e equal))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-slow-issue-append-of-nil
   (equal (append nil rest) rest)
   :hints (("Goal" :in-theory (enable binary-append)))))

(local
 (defthmd s14-slow-issue-root-fields-determine-the-observer
   (let* ((pre (s14-public-native-pre prior 1 rx))
          (post (s14-public-native-post prior 1 rx))
          (args (s14-slow-issue-arguments t a-address a b-address b)))
     (implies (and (s14-slow-issue-source-aliases-observed-p "native-arg0" prior rx)
                   (s14-slow-issue-source-aliases-observed-p "native-arg1" prior rx)
                   (equal (s14-issued-pin-word "native-arg0" pre) (loghead 64 a))
                   (equal (s14-issued-pin-word "root/radicand_shift_q/D" pre) a)
                   (not (s14-slow-pin-field-good "root/radicand_shift_q" 46 (loghead 45 a) pre post)))
       (and (equal (s14-native-issued-arguments :root :isqrt args pre post) args)
            (not (s14-native-issue-differences :root :isqrt args pre post)))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-slow-issue-arguments s14-slow-issue-source-aliases-observed-p
                  s14-slow-issue-name s14-native-issue-differences s14-native-issued-arguments
                  s14-issued-pin-word s14-check-terminal-aliases s14-issued-field s14-issue-value
                  s14-substitute-native-arg s14-slow-issue-append-of-nil nth
                  (:e string-append) (:e member-equal) (:e member-eq) (:e s14-probe-arity) (:e <) (:e endp) (:e zp)
                  (:e binary-+) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
               (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-slow-issue-divider-fields-determine-the-observer
   (let* ((pre (s14-public-native-pre prior 1 rx))
          (post (s14-public-native-post prior 1 rx))
          (args (s14-slow-issue-arguments nil a-address a b-address b))
          (m (s14-issued-pin-word "divider/dividend_shift_q/D" pre))
          (sign (s14-issued-pin-word "divider/negative_q/D" pre)))
     (implies (and (s14-slow-issue-source-aliases-observed-p "native-arg0" prior rx)
                   (s14-slow-issue-source-aliases-observed-p "native-arg1" prior rx)
                   (equal (s14-issued-pin-word "native-arg0" pre) (loghead 64 a))
                   (equal (s14-issued-pin-word "native-arg1" pre) (loghead 64 b))
                   (equal (s14-issued-pin-word "divider/divisor_q/D" pre) b)
                   (natp m) (bitp sign)
                   (equal (if (equal sign 1) (- m) m) a)
                   (not (s14-slow-pin-field-good "divider/dividend_shift_q" 64
                          (loghead 64 (abs (logext 64 a))) pre post))
                   (not (s14-slow-pin-field-good "divider/divisor_q" 64 (loghead 64 b) pre post))
                   (not (s14-slow-pin-field-good "divider/negative_q" 1
                          (if (< (logext 64 a) 0) 1 0) pre post))
                   (not (s14-slow-pin-field-good "divider/divide_by_zero_q" 1
                          (if (eql (loghead 64 b) 0) 1 0) pre post)))
       (and (equal (s14-native-issued-arguments :divider :div args pre post) args)
            (not (s14-native-issue-differences :divider :div args pre post)))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-slow-issue-arguments s14-slow-issue-source-aliases-observed-p
                  s14-slow-issue-name s14-native-issue-differences s14-native-issued-arguments
                  s14-issued-pin-word s14-check-terminal-aliases s14-issued-field s14-issue-value
                  s14-substitute-native-arg s14-slow-issue-append-of-nil nth
                  (:e string-append) (:e member-equal) (:e member-eq) (:e s14-probe-arity) (:e <) (:e endp) (:e zp)
                  (:e binary-+) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
               (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-slow-issue-unsigned-pins-classify-as-their-value
   (implies (unsigned-byte-p width word)
     (equal (s14-snapshot-classify-strobes word) word))
   :hints (("Goal" :in-theory (enable unsigned-byte-p s14-snapshot-classify-strobes)))))

(local
 (defthmd s14-slow-issue-positive-divisor-is-nonzero
   (implies (posp word) (not (equal word 0)))
   :hints (("Goal" :in-theory (enable posp)))))

(defthmd s14-slow-issue-fitted-payload-checks-and-consumed-operands-are-exact
  (let* ((env (s14-public-native-base 1 rx prior))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (args (s14-slow-issue-arguments rootp a-address a b-address b))
         (class (if rootp :root :divider))
         (op (if rootp :isqrt :div)))
    (implies (and (bitp rx) (booleanp rootp)
                  (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1)
                  (s14-slow-issue-original-input-domain-p rootp a b)
                  (equal (svex-eval (s14-iterative-request-numerator) env) (loghead 64 a))
                  (implies (not rootp)
                    (and (equal (svex-eval (s14-iterative-request-denominator) env) (loghead 64 b))
                         (s14-slow-issue-selected-denominator-positive-p prior rx))))
      (and (equal (s14-native-issued-arguments class op args pre post) args)
           (not (s14-native-issue-differences class op args pre post)))))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use ((:instance s14-slow-issue-request-values-have-the-fitted-input-widths
                     (x (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 rx prior)))
                     (d (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 rx prior))))
          (:instance s14-slow-issue-unsigned-pins-classify-as-their-value
                     (width (if rootp 45 64))
                     (word (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 rx prior))))
          (:instance s14-slow-issue-unsigned-pins-classify-as-their-value
                     (width 64)
                     (word (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 rx prior))))
          s14-slow-issue-the-sampled-operand-pins-share-the-real-source-words
          s14-slow-issue-cataloged-root-port-delivers-the-unsigned-45-bit-radicand
          s14-slow-issue-cataloged-divider-ports-deliver-magnitude-sign-positive-divisor-and-zero
          s14-slow-issue-return-magnitude-and-sign-recover-the-full-signed-numerator
          (:instance acl2::loghead-identity (size 45) (i a)))
    :in-theory (union-theories '(s14-slow-issue-original-input-domain-p
                  s14-slow-issue-selected-denominator-positive-p
                  booleanp s14-slow-issue-positive-divisor-is-nonzero
                  s14-slow-issue-root-fields-determine-the-observer
                  s14-slow-issue-divider-fields-determine-the-observer
                  s14-div-magnitude (:e bitp) (:e equal))
               (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(local
 (defthmd s14-slow-issue-one-or-two-operands-are-their-list-prefix
   (implies (equal (len operands) (if rootp 1 2))
     (and (consp operands)
          (if rootp (atom (cdr operands))
            (and (consp (cdr operands)) (atom (cddr operands))))))
   :hints (("Goal" :cases (rootp (consp operands) (consp (cdr operands)) (consp (cddr operands)))
     :expand ((len operands) (len (cdr operands)) (len (cddr operands)))
     :in-theory (enable len) :do-not-induct t))))

(local
 (defthmd s14-slow-issue-one-or-two-args-have-the-observer-entry-shape
   (implies (equal (len operands) (if rootp 1 2))
     (let ((args (acl2::tp-args operands indices ram rom tape)))
       (equal (s14-slow-issue-arguments rootp (caar args) (cadar args) (caadr args) (cadadr args))
              args)))
   :hints (("Goal" :cases (rootp)
     :use s14-slow-issue-one-or-two-operands-are-their-list-prefix
     :expand ((acl2::tp-args operands indices ram rom tape)
              (acl2::tp-args (cdr operands) indices ram rom tape)
              (acl2::tp-args (cddr operands) indices ram rom tape))
     :in-theory (union-theories '(s14-slow-issue-arguments atom car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-slow-issue-literal-transaction-supplies-op-and-argument-shape
  (let* ((tx (acl2::tp-get :txn ref)) (args (cadr tx)))
    (implies (and (booleanp rootp) (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                  (s14-slow-issue-cursor-aligned-p pc i j k ell pos limit rom ref))
      (and (equal (car tx) (if rootp :isqrt :div))
           (equal (s14-slow-issue-arguments rootp (caar args) (cadar args) (caadr args) (cadadr args))
                  args))))
  :hints (("Goal"
    :use (s14-slow-issue-age-two-intake-uses-the-literal-tp-get-transaction
          s14-slow-issue-all-twenty-sites-use-their-original-instruction-template
          (:instance s14-slow-issue-one-or-two-args-have-the-observer-entry-shape
                     (operands (cddr (nth pc *s14-pc-insns*)))
                     (indices (s14-entry-locals i j k ell pos))
                     (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-slow-issue-checked-site-p acl2::tp-transaction
                 (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
