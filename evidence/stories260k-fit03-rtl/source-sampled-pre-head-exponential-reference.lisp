(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-exponential" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rom/native-rom" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defund s03-reference-exponential-word (index)
  (acl2::tp-read (list :rom :exp 0 0 index) nil (acl2::stories260k-fixed-rom) nil)))

(local (defun s03-exponential-image-agrees-with-reference-p (count)
  (if (zp count) t
    (let ((index (1- count)))
      (and (equal (nth index (s260-trained-rom-words :exp)) (s03-reference-exponential-word index))
           (s03-exponential-image-agrees-with-reference-p index))))))

(local (defthmd s03-all-4097-exponential-words-match-the-sampled-reference-model
  (s03-exponential-image-agrees-with-reference-p 4097)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-exponential-image-agrees-with-reference-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-exponential-index-below-the-checked-bound-selects-its-reference-value
  (implies (and (natp index) (natp count) (< index count)
                (s03-exponential-image-agrees-with-reference-p count))
    (equal (nth index (s260-trained-rom-words :exp)) (s03-reference-exponential-word index)))
  :hints (("Goal"
           :induct (s03-exponential-image-agrees-with-reference-p count)
           :in-theory (e/d (s03-exponential-image-agrees-with-reference-p)
                           (nth s03-reference-exponential-word s260-trained-rom-words))))))

(local (defthmd s03-the-reference-exponential-read-ignores-scratch-and-tape
  (equal (acl2::tp-read (list :rom :exp 0 0 index) nil rom nil)
         (acl2::tp-read (list :rom :exp 0 0 index) ram rom tape))
  :hints (("Goal" :in-theory (e/d (acl2::tp-read) (acl2::tp-get))))))

(defthmd s03-an-in-range-trained-exponential-port-word-is-the-exact-reference-read
  (let ((value (acl2::tp-read (list :rom :exp 0 0 index) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (natp index) (< index 4097))
      (and (equal (nth index (s260-trained-rom-words :exp)) value)
           (s260-exp-encoded-word-p value))))
  :hints (("Goal"
           :use (s03-all-4097-exponential-words-match-the-sampled-reference-model
                 (:instance s03-each-exponential-index-below-the-checked-bound-selects-its-reference-value (count 4097))
                 (:instance s03-the-reference-exponential-read-ignores-scratch-and-tape
                            (rom (acl2::stories260k-fixed-rom)))
                 s260-all-model-exp-words-encoded
                 (:instance s260-exp-encoded-at (idx index) (words (s260-trained-rom-words :exp))))
           :in-theory (union-theories '(s03-reference-exponential-word (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-sampled-exponential-sites-use-the-single-named-accumulator-operand
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled)))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)))
      (and (natp pc) (< pc 98) (equal (caar decoded) :lut) (equal (cddar decoded) '((:a))))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(member-equal (:e nth) (:e equal) (:e car) (:e cdr) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-decoded-sampled-exponential-transaction-returns-its-second-argument
  (b* ((rom (acl2::stories260k-fixed-rom))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (args (cadr tx))
       (word (cadar args))
       (index (max 0 (min 4096 word)))
       (key (list :rom :exp 0 0 index))
       (value (acl2::tp-read key (acl2::tp-get :ram sampled) rom (acl2::tp-get :tape sampled))))
    (implies (and (equal (caar decoded) :lut) (equal (cddar decoded) '((:a))))
      (and (equal (car tx) :lut)
           (equal (cadr args) (list key value))
           (equal (cadddr tx) value))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction acl2::tp-args
                                        car-cons cdr-cons binary-append endp (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
