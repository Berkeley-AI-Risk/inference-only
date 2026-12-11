(in-package "SV")
(include-book "source-pre-head-observed-array-reads"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-scalar-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-local-template-bank-has-resolved-read-keys-exactly-when-requested
  (implies (and bank (not (member-equal bank '(:rom :rotary :weights))))
    (iff (consp (s03-ordinary-reference-read-keys bank operands indexes))
         (s14-uses-bank operands bank)))
  :hints (("Goal" :induct (len operands)
           :in-theory (enable s03-ordinary-reference-read-keys s14-uses-bank s14-read-bank)))))

(local (defthm s03-the-checked-ordinary-banks-are-distinct-from-rom-roles
  (implies (s03-ordinary-reference-bank-row bank)
    (and bank (not (member-equal bank '(:rom :rotary :weights)))))
  :hints (("Goal" :in-theory (enable s03-ordinary-reference-bank-row member-equal assoc-equal)
           :do-not-induct t))
  :rule-classes nil))

(defthmd s03-the-observer-ordinary-fetch-enable-is-high-exactly-for-a-template-read
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (model (assoc-equal bank *s14-model-banks*))
       (instruction (nth pc *s14-pc-insns*)))
    (implies (and (s03-ordinary-reference-bank-row bank)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s260-core-pin (cadr model) observed-pre)
             (if (s14-uses-bank (cddr instruction) bank) 1 0))))
  :hints (("Goal"
           :use (s03-the-checked-ordinary-banks-are-distinct-from-rom-roles
                 s03-the-actual-array-read-probes-project-the-fitted-enable-address-and-captured-word
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (age 0) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-live-ordinary-scratch-port-addresses-its-reference-transaction-keys
                            (age 0) (live 1) (store 0)
                            (token (s03-head-contact "token_operand"
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))
                            (arg0 (s03-head-contact "arg0"
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 (:instance s03-a-local-template-bank-has-resolved-read-keys-exactly-when-requested
                            (operands (cddr (nth pc *s14-pc-insns*)))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-scratch-address-environment
                                          s03-ordinary-scratch-controls-match-transaction-keys-p
                                          iff car-cons cdr-cons (:e equal) (:e bitp))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-observer-scalar-fetch-enable-is-high-exactly-for-a-template-read
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (paths (s03-scalar-observer-fetch-paths bank))
       (instruction (nth pc *s14-pc-insns*)))
    (implies (and (s03-scalar-bank-row bank)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s260-common-enable (s260-port-values paths observed-pre))
             (if (s14-uses-bank (cddr instruction) bank) 1 0))))
  :hints (("Goal"
           :use ((:instance s03-the-observed-scalar-fetch-enable-is-the-actual-source-fetch-control
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-the-released-pre-head-scalar-fetch-enable-selects-exactly-a-required-age-zero-source
                            (age 0) (common (s260-source-configuration))))
           :in-theory (set-difference-theories
                        (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
