(in-package "SV")
(include-book "source-pre-head-exponential-bubbles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-control-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-range"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-index-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-exponential-response-safe-p (sample)
  (and (equal (s03-head-contact "exp_fault" sample) 0)
       (equal (s03-head-contact "exp_range" sample) 0)))

(local (defthmd s03-numbered-exponential-control-words-provide-their-reset-bubble-bindings
  (let ((env (pairlis$ *s260-exp-names* words)))
    (and (implies (equal (car words) 0) (s260-binding-agrees-p '(("request_valid_i" . 0)) env))
         (implies (equal (caddr words) 0) (s260-binding-agrees-p '(("rst_n" . 0)) env))
         (implies (equal (cadddr words) 1) (s260-binding-agrees-p '(("clear_i" . 1)) env))))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p pairlis$ nth svex-env-lookup-of-cons-split
                              4vec-fix-of-4vec)
           :do-not-induct t))))

(local (defthmd s03-the-zero-exponential-input-word-is-the-request
  (equal (nth 0 words) (car words))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-first-exponential-input-word-is-the-index
  (equal (nth 1 words) (cadr words))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-exponential-response-probes-project-the-named-safe-response
  (b* ((response (s03-measured-paths *s03-physical-exp-core-paths* post))
       (response-without-range
        (s03-measured-paths '(("core" . "exp_valid") ("core" . "exp_value") ("core" . "exp_fault")) post)))
    (and (equal (car response) (s03-head-contact "exp_valid" post))
         (equal (caddr response) (s03-head-contact "exp_fault" post))
         (equal (cadddr response) (s03-head-contact "exp_range" post))
         (equal (caddr response-without-range) (s03-head-contact "exp_fault" post))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) (:e endp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-asserted-reset-or-clear-clock-establishes-an-idle-safe-exponential-response
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (or (equal (s03-head-contact "rst_n" pre) 0)
                 (equal (s03-head-contact "cancel" pre) 1))
      (and (s03-exponential-response-safe-p post)
           (equal (s03-head-contact "exp_valid" post) 0))))
  :hints (("Goal"
           :use (s03-the-exponential-child-reset-and-clear-are-the-measured-source-controls
                 (:instance s03-numbered-exponential-control-words-provide-their-reset-bubble-bindings
                            (words (s03-physical-exp-input-values env)))
                 stories260k-fit03-reset-clear-and-no-request-have-the-measured-exponential-valid-fault-and-range-effects
                 (:instance s03-the-exponential-response-probes-project-the-named-safe-response
                            (post (mv-nth 2 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-exponential-response-safe-p) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-released-no-request-clock-leaves-the-exponential-response-idle-and-safe
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (s03-exponential-response-safe-p pre)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (car (s03-physical-exp-input-values env)) 0))
      (and (s03-exponential-response-safe-p post)
           (equal (s03-head-contact "exp_valid" post) 0))))
  :hints (("Goal"
           :use ((:instance s03-numbered-exponential-control-words-provide-their-reset-bubble-bindings
                            (words (s03-physical-exp-input-values env)))
                 stories260k-fit03-reset-clear-and-no-request-have-the-measured-exponential-valid-fault-and-range-effects
                 s03-a-released-exponential-clock-with-safe-prior-response-and-request-keeps-the-range-clear
                 (:instance s03-the-exponential-response-probes-project-the-named-safe-response
                            (post (mv-nth 2 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-exponential-response-safe-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-released-in-range-configured-exponential-request-preserves-response-safety
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env)))
    (implies (and (s03-exponential-response-safe-p pre)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (car (s03-physical-exp-input-values env)) 1)
                  (unsigned-byte-p 64 (s03-head-contact "arg0" pre)))
      (s03-exponential-response-safe-p post)))
  :hints (("Goal"
           :use ((:instance s03-the-physical-child-exponential-index-is-the-signed-operand-clamp
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-an-enabled-released-exponential-clock-returns-the-trained-value-at-the-clamped-operand)
                 (:instance s03-a-released-exponential-clock-with-safe-prior-response-and-request-keeps-the-range-clear
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-exponential-response-probes-project-the-named-safe-response
                            (post (mv-nth 2 (s03-work-edge
                                            (s03-source-edge-environment prior pins (s260-source-configuration)))))))
           :in-theory (union-theories '(s03-exponential-response-safe-p s03-the-zero-exponential-input-word-is-the-request
                                        s03-the-first-exponential-input-word-is-the-index
                                        (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
