(in-package "SV")
(include-book "reference-sampled-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "source-fast-values" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-signed-issue-word-agrees-p (value encoded)
  (and (signed-byte-p 64 value) (equal encoded (loghead 64 value))))

(defund s03-simple-reference-arguments-agree-p (op args a b c)
  (let* ((first (s03-signed-issue-word-agrees-p (cadar args) a))
         (second (s03-signed-issue-word-agrees-p (cadadr args) b)))
    (case op
      ((:copy :abs :sat) first)
      ((:add :sub :max) (and first second))
      (:sign-select (and first second (s03-signed-issue-word-agrees-p (cadr (nth 2 args)) c)))
      (otherwise nil))))

(local (defthmd s03-an-agreeing-simple-issue-word-decodes-to-the-signed-reference-value
  (implies (s03-signed-issue-word-agrees-p value encoded)
    (and (unsigned-byte-p 64 encoded) (equal (logext 64 encoded) value)))
  :hints (("Goal"
           :in-theory (enable s03-signed-issue-word-agrees-p bitops::unsigned-byte-p-of-loghead
                              bitops::cancel-loghead-under-logext acl2::logext-identity)))))

(defthmd s03-agreeing-simple-issue-words-evaluate-to-the-reference-arithmetic-value
  (implies (s03-simple-reference-arguments-agree-p op args a b c)
    (and (s260-fast-needed-p op a b c d w10 exp)
         (equal (s260-fast-reference op a b c d w10 exp) (acl2::tp-value op args))))
  :hints (("Goal"
           :use ((:instance s03-an-agreeing-simple-issue-word-decodes-to-the-signed-reference-value
                            (value (cadar args)) (encoded a))
                 (:instance s03-an-agreeing-simple-issue-word-decodes-to-the-signed-reference-value
                            (value (cadadr args)) (encoded b))
                 (:instance s03-an-agreeing-simple-issue-word-decodes-to-the-signed-reference-value
                            (value (cadr (nth 2 args))) (encoded c)))
           :in-theory (union-theories '(s03-simple-reference-arguments-agree-p s260-fast-needed-p
                                        s260-fast-reference acl2::tp-value nth member-equal car-cons cdr-cons
                                        (:e equal) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-simple-transaction-result-is-the-plain-value-of-its-arguments
  (let* ((tx (acl2::tp-transaction decoded ram rom tape)) (op (car tx)))
    (implies (and (not (equal op :embed)) (not (equal op :lut)))
      (equal (cadddr tx) (acl2::tp-value op (cadr tx)))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-transaction car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-agreeing-simple-issue-words-exclude-embedding-and-lookup
  (implies (s03-simple-reference-arguments-agree-p op args a b c)
    (and (not (equal op :embed)) (not (equal op :lut))))
  :hints (("Goal"
           :cases ((equal op :embed) (equal op :lut))
           :in-theory (union-theories '(s03-simple-reference-arguments-agree-p (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-agreeing-simple-issue-words-compute-the-exact-sampled-reference-transaction-value
  (let* ((tx (acl2::s03-sampled-decoded-transaction rom sampled)) (op (car tx)))
    (implies (s03-simple-reference-arguments-agree-p op (cadr tx) a b c)
      (and (s260-fast-needed-p op a b c d w10 exp)
           (equal (s260-fast-reference op a b c d w10 exp) (cadddr tx)))))
  :hints (("Goal"
           :use ((:instance s03-agreeing-simple-issue-words-exclude-embedding-and-lookup
                            (op (car (acl2::s03-sampled-decoded-transaction rom sampled)))
                            (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
                 (:instance s03-agreeing-simple-issue-words-evaluate-to-the-reference-arithmetic-value
                            (op (car (acl2::s03-sampled-decoded-transaction rom sampled)))
                            (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
                 (:instance s03-the-simple-transaction-result-is-the-plain-value-of-its-arguments
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (ram (acl2::tp-get :ram sampled))
                            (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
