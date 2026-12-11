(in-package "SV")
(include-book "source-pre-head-rotary-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-rotary-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-two-rotary-storage-bindings-are-fixed-by-the-board-configuration
  (let ((configuration (s03-source-config (s260-source-configuration))))
    (and (s260-binding-agrees-p *s03-rotary-clock-model-bindings* configuration)
         (svex-env-boundp (caar *s03-rotary-clock-model-bindings*) configuration)
         (svex-env-boundp (caadr *s03-rotary-clock-model-bindings*) configuration)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-binding-agrees-p) (:e s03-source-config)
                                              (:e s260-source-configuration) (:e svex-env-boundp))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-actual-service-environment-keeps-the-configured-rotary-storage-bindings
  (s260-binding-agrees-p *s03-rotary-clock-model-bindings*
                         (s03-source-edge-environment prior pins (s260-source-configuration)))
  :hints (("Goal"
           :use s03-the-two-rotary-storage-bindings-are-fixed-by-the-board-configuration
           :in-theory (union-theories '(s260-binding-agrees-p s03-source-edge-environment
                                        svex-env-lookup-of-append svex-env-boundp-of-append
                                        svex-env-lookup-of-cons-split svex-env-boundp-of-cons-split
                                        acons car-cons cdr-cons binary-append
                                        (:e svar-fix) (:e svar-p) (:e equal) (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-rotary-word-offset-is-the-aligned-physical-address
  (implies (natp address)
    (equal (4vec-concat 4 0 (4vec-rsh 4 (ash address 4))) (ash address 4)))
  :hints (("Goal"
           :in-theory (enable 4vec-rsh 4vec-shift-core 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::logapp-of-i-0 bitops::logtail-of-ash)))))

(local (defthmd s03-the-physical-rotary-word-alignment-recovers-the-word-index
  (implies (natp address)
    (equal (logtail 4 (* 16 address)) address))
  :hints (("Goal"
           :use ((:instance bitops::ash-is-expt-*-x (bitops::x address) (bitops::n 4))
                 (:instance bitops::logtail-of-ash (bitops::x address) (bitops::sh1 4) (bitops::sh2 4)))
           :in-theory (e/d (bitops::ash-of-n-0) (ash logtail))
           :do-not-induct t))))

(local (defthmd s03-the-configured-rotary-bypass-form-reads-an-aligned-word-or-holds
  (implies (and (bitp enable) (4vec-p old) (natp address))
    (equal (svex-eval (s03-rotary-bypass-expression)
             (pairlis$ '("enable" "address" "old") (list enable (ash address 4) old)))
           (if (equal enable 1)
               (loghead 16 (logtail (* 16 address) (s260-rom-bit-image :rotary)))
             (4vec-concat 16 old 0))))
  :hints (("Goal"
           :cases ((equal enable 1))
           :in-theory (e/d (s03-rotary-bypass-expression s03-the-rotary-word-offset-is-the-aligned-physical-address
                            s03-the-physical-rotary-word-alignment-recovers-the-word-index
                            svex-eval svex-apply svex-env-fastlookup svex-env-lookup-of-cons-split
                            4vec-part-select 4vec-zero-ext 4vec-?* 3vec-?* 4vec-rsh 4vec-shift-core 4vec-concat
                            4vec->upper 4vec->lower 4vec 2vec-p 2vec->val 4vec-fix bitp
                            bitops::loghead-of-loghead-2 bitops::ash-is-expt-*-x)
                           (svex-env-lookup s260-rom-bit-image))
           :do-not-induct t))))

(defthm stories260k-fit03-the-actual-configured-rotary-port-loads-the-signed-reference-word-or-holds
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & & post) (s03-work-edge env))
       (inputs (svexlist-eval *s03-rotary-clock-input-equations* env))
       (word (acl2::tp-read (s260-address-from-pins :rotary address) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (bitp enable) (unsigned-byte-p 10 address)
                  (equal inputs (list enable (ash address 4) old)) (4vec-p old))
      (and (signed-byte-p 16 word)
           (equal (s03-measured-paths *s03-rotary-clock-output-paths* post)
                  (list (if (equal enable 1) (loghead 16 word) (4vec-concat 16 old 0)))))))
  :hints (("Goal"
           :use (s03-the-actual-service-environment-keeps-the-configured-rotary-storage-bindings
                 s03-the-configured-rotary-bypass-form-reads-an-aligned-word-or-holds
                 stories260k-fit03-the-configured-rotary-image-selects-the-exact-signed-reference-word
                 (:instance s03-the-compiled-rotary-clock-matches-the-configured-rom-read-or-hold
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
