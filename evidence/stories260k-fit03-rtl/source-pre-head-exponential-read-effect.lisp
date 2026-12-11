(in-package "SV")
(include-book "source-pre-head-exponential-observer-links"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-index-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-observer-reads-a-defined-exponential-output-as-its-unsigned-word
  (implies (unsigned-byte-p 31 word) (equal (s260-pin-word word 31 nil) word))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower
                              2vec-p 2vec->val acl2::loghead-identity)
           :do-not-induct t))))

(local (defthmd s03-the-post-exponential-response-facts-use-the-observed-value-contact
  (equal (s03-measured-paths '(("core" . "exp_valid") ("core" . "exp_value") ("core" . "exp_fault")) post)
         (list (s03-head-contact "exp_valid" post) (s03-head-contact "exp_value" post)
               (s03-head-contact "exp_fault" post)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) (:e endp)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-physical-exponential-input-positions-zero-and-one-are-request-and-index
  (and (equal (nth 0 words) (car words)) (equal (nth 1 words) (cadr words)))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s03-the-ordered-rom-observer-records-the-exact-exponential-request-after-weight-and-rotary-rows
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (words (s03-physical-exp-input-values env))
       (address (s260-pin '("core" "rotary_rom" . "AD") observed-pre)))
    (implies (and (bitp enable) (equal (car words) enable)
                  (implies (equal enable 1)
                    (and (equal (cadr words) index) (natp index)
                         (unsigned-byte-p 31 word)
                         (equal (s03-head-contact "exp_value" post) word))))
      (equal (s260-rom-rows observed-pre observed-post)
             (append
              (s260-observed-lane
               (s260-core-pin "weight_read" observed-pre) :weights
               (s260-address-from-pins :weights (s260-core-pin "weight_addr" observed-pre))
               (s260-pin-word (s260-core-pin "weight_q" observed-post) 10 t))
              (s260-observed-lane
               (s260-pin '("core" "rotary_rom" . "CE") observed-pre) :rotary
               (s260-address-from-pins :rotary (if (natp address) (logtail 4 address) :unobserved))
               (s260-pin-word (s260-pin '("core" "rotary_rom" . "DO") observed-post) 16 t))
              (if (equal enable 1) (list (list :exp (list :rom :exp 0 0 index) word)) nil)))))
  :hints (("Goal"
           :use (s03-the-ordered-exponential-observer-reads-the-measured-request-and-index
                 s03-the-ordered-exponential-observer-reads-the-measured-response-word
                 s03-the-observer-reads-a-defined-exponential-output-as-its-unsigned-word)
           :cases ((equal enable 1))
           :in-theory (union-theories '(s260-rom-rows s260-observed-lane s260-address-from-pins
                                        bitp member-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-configured-enabled-exponential-read-loads-the-reference-word-for-the-actual-clamped-index
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       (operand (s03-head-contact "arg0" pre))
       (index (s03-exp-index-of-signed-word operand))
       (value (acl2::tp-read (list :rom :exp 0 0 index) ram (acl2::stories260k-fixed-rom) tape))
       (words (s03-physical-exp-input-values env)))
    (implies (and (equal (car words) 1) (unsigned-byte-p 64 operand)
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (natp index) (< index 4097) (equal (cadr words) index)
           (unsigned-byte-p 31 value) (equal (s03-head-contact "exp_value" post) value))))
  :hints (("Goal"
           :use ((:instance s03-the-physical-child-exponential-index-is-the-signed-operand-clamp
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 stories260k-fit03-an-enabled-released-exponential-clock-returns-the-trained-value-at-the-clamped-operand
                 (:instance s03-an-in-range-trained-exponential-port-word-is-the-exact-reference-read
                            (index (s03-exp-index-of-signed-word
                                    (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                       (s03-source-edge-environment prior pins (s260-source-configuration)))))))))
           :in-theory (union-theories '(
                                        s03-physical-exponential-input-positions-zero-and-one-are-request-and-index
                                        s03-the-post-exponential-response-facts-use-the-observed-value-contact
                                        s260-exp-encoded-word-p cons-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
