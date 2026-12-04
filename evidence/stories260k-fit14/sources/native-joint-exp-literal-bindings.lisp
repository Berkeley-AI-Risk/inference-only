; The EXP observer address uses the same old physical A operand latch as
; the reached scalar-state proof.
(in-package "SV")

(include-book "native-fetch-exp-literal-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-selected-operand-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-registers" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthmd s14-exp-row-address-uses-the-actual-old-scalar-a-operand
  (equal (s14-fetch-exp-operand-bits prior rx)
         (s14-scalar-actual-word :a t prior))
  :hints (("Goal"
    :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field
             (field '("exp address operand" ("core" . "a_operand") 64))
             (rst 1)))
    :in-theory (union-theories '(s14-fetch-exp-operand-bits s14-scalar-actual-word
          s14-scalar-native-part (:e s14-fetch-exp-operand-term) (:e s14-public-previous-term)
          (:e s14-scalar-native-lane)
          (:e assoc-equal) (:e len) (:e nth) (:e s14-public-register-key)
          (:e equal) (:e car) (:e cdr) (:e natp) (:e svar-fix)
          (:e s14-machine-tables) (:e svex-env-boundp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-exact-scalar-a-bits-supply-the-qualified-literal-exp-fetch
  (let* ((rom (acl2::stories260k-fixed-rom))
         (a (acl2::tp-read '(:a) (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))
         (base (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (equal (svex-eval (s14-exp-native-next-request) base) 1)
                  (equal (s14-scalar-actual-word :a t prior) (loghead 64 a))
                  (signed-byte-p 64 a))
      (and (s14-fetch-exp-qualified-request-p prior rx)
           (s14-fetch-exp-operand-matches-the-original-read prior rx ref))))
  :hints (("Goal"
    :use (s14-exp-row-address-uses-the-actual-old-scalar-a-operand
          (:instance s14-physical-exp-request-needs-only-a-defined-selected-operand-and-old-controls
            (rst 1))
          (:instance bitops::unsigned-byte-p-of-loghead
            (bitops::size 64) (bitops::size1 64)
            (bitops::i (acl2::tp-read '(:a) (acl2::tp-get :ram ref)
                         (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref))))
          (:instance bitops::cancel-loghead-under-logext
            (bitops::m 64) (bitops::n 64)
            (bitops::x (acl2::tp-read '(:a) (acl2::tp-get :ram ref)
                         (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref)))))
    :in-theory (union-theories '(s14-fetch-exp-qualified-request-p
          s14-fetch-exp-operand-matches-the-original-read acl2::logext-identity
          (:type-prescription acl2::loghead-type)
          (:e bitp) (:e equal) (:e <) (:e nfix) (:e posp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
