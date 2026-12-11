(in-package "SV")
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-divider-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-selected-faults"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-final-divider-scalar-inputs-match-p (age saved numerator denominator)
  (let ((words (s03-saved-scalar-words (equal age 0) saved)))
    (and (equal (nth 3 words) numerator) (equal (nth 2 words) denominator))))

(defthmd s03-the-final-divider-arguments-preserve-the-defined-bus-encodings
  (implies (and (unsigned-byte-p 64 x) (signed-byte-p 48 d) (posp d))
    (and (unsigned-byte-p 48 d)
         (equal (4vec-concat 64 x 0) x)
         (equal (4vec-concat 64 d 0) d)
         (equal (4vec-concat 64 (4vec-sign-ext 48 d) 0) d)))
  :hints (("Goal"
           :in-theory (enable unsigned-byte-p signed-byte-p posp integer-range-p
                              4vec-sign-ext 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity acl2::logext-identity))))

(defthmd s03-the-released-final-divider-pre-edge-decodes-the-exact-input-gates
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (cursor (list 1 0 96 age lane 0 0 0 pos pos)))
    (implies (and (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (unsigned-byte-p 7 age)
           (equal (s03-head-contact "rst_n" pre) 1)
           (equal (s03-head-contact "pc" pre) 96)
           (equal (s03-head-contact "op" pre) 9)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
           (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
           (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 9))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre)
                  (list 96 age 1)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 96 age lane 0 0 0 pos pos)))
                 (:instance stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                            (pc 96)))
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons
                                        (:e s03-final-normalization-opcode) (:e bitp) (:e member-equal)
                                        (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-final-divider-keeps-the-operand-words-in-the-match-relation
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 64 x)
                  (signed-byte-p 48 d) (posp d)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list 96 age 1))
                  (s03-final-divider-scalar-inputs-match-p age prior x d))
      (s03-final-divider-scalar-inputs-match-p (1+ age) next x d)))
  :hints (("Goal"
           :use (s03-the-final-divider-arguments-preserve-the-defined-bus-encodings
                 stories260k-fit03-the-final-divider-fetch-captures-the-saved-numerator-and-divisor-and-subsequent-clocks-hold-them)
           :cases ((equal age 0))
           :in-theory (e/d (s03-final-divider-scalar-inputs-match-p unsigned-byte-p integer-range-p)
                           (s03-work-edge s03-measured-paths s03-saved-scalar-words))
           :do-not-induct t)))

(defthmd s03-the-issued-final-divider-operands-are-the-fitted-bus-encodings
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (unsigned-byte-p 64 x) (signed-byte-p 48 d) (posp d)
                  (equal (s03-head-contact "pc" pre) 96)
                  (s03-final-divider-scalar-inputs-match-p 2 prior x d))
      (and (equal (4vec-concat 64 (s03-head-contact "arg0" pre) 0) x)
           (equal (4vec-concat 64 (s03-head-contact "arg1" pre) 0) d))))
  :hints (("Goal"
           :use (s03-the-final-divider-arguments-preserve-the-defined-bus-encodings
                 stories260k-fit03-the-final-divider-issue-ports-read-the-physical-captured-numerator-and-divisor)
           :in-theory (union-theories '(s03-final-divider-scalar-inputs-match-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-final-divider-fault-checks-are-quiet-at-every-age-with-the-selected-handshake
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-head-contact "op" pre) 9)
                  (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
                  (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
                  (implies (equal age 2) (equal (s03-head-contact "div_ready" pre) 1))
                  (implies (equal age 127)
                    (and (equal (s03-head-contact "div_valid" pre) 1)
                         (equal (s03-head-contact "div_fault" pre) 0))))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use stories260k-fit03-normalization-fault-checks-need-only-the-active-selected-engine-contacts
           :cases ((equal age 2) (equal age 127))
           :in-theory (union-theories '((:e equal) (:e member-equal) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
