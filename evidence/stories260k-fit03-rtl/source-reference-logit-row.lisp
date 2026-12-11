(in-package "SV")
(include-book "source-head-dot-range"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "../stage-47/trained-logits/trained-logits" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-encode-reference-logit-operands (pairs)
  (if (endp pairs) nil
    (cons (cons (loghead 10 (caar pairs)) (loghead 16 (cadar pairs)))
          (s03-encode-reference-logit-operands (cdr pairs)))))

(defthmd s03-encoding-the-reference-row-keeps-the-number-and-widths-of-the-operands
  (and (equal (len (s03-encode-reference-logit-operands pairs)) (len pairs))
       (s03-head-dot-operands-p (s03-encode-reference-logit-operands pairs)))
  :hints (("Goal" :induct (s03-encode-reference-logit-operands pairs)
           :in-theory (enable s03-head-dot-operands-p len))))

(local (defthmd s03-the-signed-reference-word-pairs-are-the-same-mathematical-dot-terms
  (implies (and (integerp accumulator) (acl2::s14-dot-inputsp pairs 10 16))
    (equal (acl2::s14-dot-scan pairs accumulator)
           (+ accumulator (s03-head-reference-dot-sum (s03-encode-reference-logit-operands pairs)))))
  :hints (("Goal" :induct (acl2::s14-dot-scan pairs accumulator)
           :in-theory (e/d (acl2::s14-dot-scan acl2::s14-dot-inputsp acl2::s14-m1-op
                            acl2::tp-value acl2::logext-identity s03-head-reference-dot-sum)
                           (signed-byte-p integer-range-p))))))

(local (defthm s03-the-reference-dot-is-an-integer
  (integerp (s03-head-reference-dot-sum operands))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable s03-head-reference-dot-sum)))))

(defund s03-reference-tied-logit-operand-words (row pos ram tape)
  (let* ((rom (acl2::stories260k-fixed-rom))
         (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape)))
    (s03-encode-reference-logit-operands (acl2::s14-project-terms 64 0 :emb :n 0 row normalized rom tape))))

(defthm stories260k-fit03-the-sixty-four-tied-reference-macs-give-the-original-trained-vocabulary-logit
  (let* ((rom (acl2::stories260k-fixed-rom))
         (result (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape))
         (actual (acl2::tp-read (list :logit row) result rom tape)))
    (implies (unsigned-byte-p 9 row)
      (equal (logext 40 (s03-head-accumulate-mac-words
                         (s03-reference-tied-logit-operand-words row pos ram tape) 0))
             actual)))
  :hints (("Goal"
           :use ((:instance acl2::s14-all-512-real-trained-logits-fit-their-banks-from-arbitrary-ram
                            (acl2::token row) (acl2::pos pos) (acl2::ram ram) (acl2::tape tape))
                 (:instance acl2::s14-rms-entire-output-span-is-a16
                            (acl2::n 64) (acl2::j 0) (acl2::gain :final) (acl2::ell 0)
                            (acl2::pos pos) (acl2::ram ram) (acl2::tape tape) (acl2::rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::s14-fixed-w10-row-needs-only-the-activation-bound
                            (acl2::n 64) (acl2::j 0) (acl2::w :emb) (acl2::src :n) (acl2::ell 0)
                            (acl2::r row) (acl2::tape tape)
                            (acl2::ram (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-the-signed-reference-word-pairs-are-the-same-mathematical-dot-terms
                            (pairs (acl2::s14-project-terms 64 0 :emb :n 0 row
                                     (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram (acl2::stories260k-fixed-rom) tape)
                                     (acl2::stories260k-fixed-rom) tape))
                            (accumulator 0))
                 (:instance stories260k-fit03-all-sixty-four-tied-logit-macs-fit-and-decode-to-the-exact-signed-reference-dot
                            (operands (s03-reference-tied-logit-operand-words row pos ram tape)))
                 (:instance s03-encoding-the-reference-row-keeps-the-number-and-widths-of-the-operands
                            (pairs (acl2::s14-project-terms 64 0 :emb :n 0 row
                                     (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram (acl2::stories260k-fixed-rom) tape)
                                     (acl2::stories260k-fixed-rom) tape))))
           :in-theory (union-theories '(s03-reference-tied-logit-operand-words
                                        acl2::s14-project-terms-length unsigned-byte-p integer-range-p natp
                                        (:e nfix) (:e member-equal) (:e equal) (:e <) (:e expt)
                                        acl2::unicity-of-0 fix
                                        (:type-prescription s03-the-reference-dot-is-an-integer) (:e integerp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
