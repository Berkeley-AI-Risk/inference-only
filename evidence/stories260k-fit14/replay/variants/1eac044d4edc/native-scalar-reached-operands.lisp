; Supply the EXP A and embedding token data to their separate consumers.
(in-package "SV")

(include-book "native-scalar-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-an-enabled-exp-a-fetch-supplies-the-exact-original-64-bit-operand
  (implies (and (bitp rx)
                (equal (car (s14-scalar-clock-word :a prior 1 rx)) 1)
                (s14-native-defined-scalar-agrees :a marks prior ram rom tape)
                (acl2::s14-word-defined '(:a) marks))
    (equal (s14-scalar-actual-word :a t (s14-public-native-high prior 1 rx))
           (loghead 64 (acl2::tp-read '(:a) ram rom tape))))
  :hints (("Goal"
    :use ((:instance s14-an-enabled-defined-native-scalar-fetch-copies-the-original-model-cell
            (bank :a) (rst 1)))
    :in-theory (union-theories '((:e s14-scalar-m1-width) (:e assoc-equal) (:e bitp))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-scalar-history-delivers-the-a-latch-to-the-exp-consumer
  (let* ((initial (s14-public-native-high (s14-native-cold powerup) 0 1))
         (ref0 (acl2::tp-reset))
         (out (s14-fitted-scalar-service-prefix history 1 rom initial nil ref0 nil))
         (prior (car out)) (ref (caddr out)) (marks (cadddr out))
         (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
         (a (s14-scalar-actual-word :a t (s14-public-native-high prior 1 rx))))
    (implies (and (s14-scalar-literal-clock-history-inputs-p :a history 1 rom initial nil ref0)
                  (acl2::s14-word-defined '(:a) marks)
                  (bitp rx)
                  (equal (car (s14-scalar-clock-word :a prior 1 rx)) 1))
      (and (integerp a)
           (equal a (loghead 64 (acl2::tp-read '(:a) ram rom tape))))))
  :hints (("Goal"
    :use ((:instance s14-scalar-literal-prefix-agrees-from-any-modeled-powerup
            (bank :a)
            (tape (acl2::tp-get :tape (caddr (s14-fitted-scalar-service-prefix history 1 rom
                     (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))))
          (:instance s14-an-enabled-exp-a-fetch-supplies-the-exact-original-64-bit-operand
            (prior (car (s14-fitted-scalar-service-prefix history 1 rom
                     (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (marks (cadddr (s14-fitted-scalar-service-prefix history 1 rom
                     (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (ram (acl2::tp-get :ram (caddr (s14-fitted-scalar-service-prefix history 1 rom
                     (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil))))
            (tape (acl2::tp-get :tape (caddr (s14-fitted-scalar-service-prefix history 1 rom
                     (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil))))))
    :in-theory (union-theories '(s14-scalar-literal-history-state-p (:e assoc-equal) (:t acl2::loghead-type)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
