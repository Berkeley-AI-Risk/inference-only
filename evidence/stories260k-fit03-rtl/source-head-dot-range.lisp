(in-package "SV")
(include-book "source-head-mac-reference-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-head-dot-operands-p (operands)
  (if (atom operands) (null operands)
    (and (consp (car operands))
         (unsigned-byte-p 10 (caar operands)) (unsigned-byte-p 16 (cdar operands))
         (s03-head-dot-operands-p (cdr operands)))))

(defun s03-head-reference-dot-sum (operands)
  (if (endp operands) 0
    (+ (* (logext 10 (caar operands)) (logext 16 (cdar operands)))
       (s03-head-reference-dot-sum (cdr operands)))))

(defun s03-head-accumulate-mac-words (operands word)
  (if (endp operands) (loghead 40 word)
    (s03-head-accumulate-mac-words
     (cdr operands)
     (loghead 40 (s03-tied-logit-mac-word word (caar operands) (cdar operands))))))

(local (fgl::def-fgl-thm s03-the-physical-weight-times-activation-is-bounded-by-the-signed-lane
  (implies (and (unsigned-byte-p 10 coeff) (unsigned-byte-p 16 activation))
    (let ((term (* (logext 10 coeff) (logext 16 activation))))
      (and (<= (- (expt 2 25)) term) (< term (expt 2 25)))))
  :rule-classes :linear))

(local (defthm s03-signed-dot-size-is-linear-in-the-number-of-mac-terms
  (implies (s03-head-dot-operands-p operands)
    (let ((sum (s03-head-reference-dot-sum operands))
          (bound (* 33554432 (len operands))))
      (and (integerp sum) (<= (- bound) sum) (<= sum bound))))
  :hints (("Goal" :induct (s03-head-reference-dot-sum operands)
           :in-theory (e/d (s03-head-dot-operands-p s03-head-reference-dot-sum len)
                           (unsigned-byte-p integer-range-p))))
  :rule-classes nil))

(local (defthmd s03-replacing-an-intermediate-word-by-its-equal-low-bits-preserves-the-low-sum
  (implies (and (integerp suffix) (integerp intermediate)
                (equal (loghead 40 word) (loghead 40 intermediate)))
    (equal (loghead 40 (+ suffix (logext 40 word)))
           (loghead 40 (+ suffix intermediate))))
  :hints (("Goal"
           :use ((:instance bitops::loghead-of-+-of-loghead-same
                            (n 40) (x suffix) (y (logext 40 word)))
                 (:instance bitops::loghead-of-+-of-loghead-same
                            (n 40) (x suffix) (y intermediate)))
           :in-theory (e/d (bitops::cancel-logext-under-loghead)
                           (bitops::loghead-of-+-of-loghead-same))))))

(local (defthmd s03-low-forty-bits-of-the-chain-are-the-reference-dot-sum-with-the-initial-word
  (implies (and (s03-head-dot-operands-p operands) (unsigned-byte-p 40 word))
    (equal (s03-head-accumulate-mac-words operands word)
           (loghead 40 (+ (logext 40 word) (s03-head-reference-dot-sum operands)))))
  :hints (("Goal"
           :induct (s03-head-accumulate-mac-words operands word)
           :in-theory (e/d (s03-head-dot-operands-p s03-head-reference-dot-sum s03-head-accumulate-mac-words)
                           (s03-tied-logit-mac-word unsigned-byte-p integer-range-p)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-the-retired-tied-logit-word-is-the-low-forty-bits-of-the-reference-multiply-add
                            (dot word) (coefficient (caar operands)) (activation (cdar operands)))
                 (:instance s03-signed-dot-size-is-linear-in-the-number-of-mac-terms
                            (operands (cdr operands)))
                 (:instance s03-replacing-an-intermediate-word-by-its-equal-low-bits-preserves-the-low-sum
                            (word (s03-tied-logit-mac-word word (caar operands) (cdar operands)))
                            (suffix (s03-head-reference-dot-sum (cdr operands)))
                            (intermediate (+ (logext 40 word)
                                             (* (logext 10 (caar operands)) (logext 16 (cdar operands)))))))
           :in-theory (enable bitops::loghead-of-+-of-loghead-same)))))

(defthm stories260k-fit03-all-sixty-four-tied-logit-macs-fit-and-decode-to-the-exact-signed-reference-dot
  (implies (and (s03-head-dot-operands-p operands) (<= (len operands) 64))
    (let ((sum (s03-head-reference-dot-sum operands)))
      (and (signed-byte-p 40 sum)
           (equal (logext 40 (s03-head-accumulate-mac-words operands 0)) sum))))
  :hints (("Goal"
           :use (s03-signed-dot-size-is-linear-in-the-number-of-mac-terms
                 (:instance s03-low-forty-bits-of-the-chain-are-the-reference-dot-sum-with-the-initial-word (word 0)))
           :in-theory (e/d (signed-byte-p integer-range-p acl2::logext-identity)
                           (s03-head-reference-dot-sum s03-head-accumulate-mac-words))))
  :rule-classes nil)
