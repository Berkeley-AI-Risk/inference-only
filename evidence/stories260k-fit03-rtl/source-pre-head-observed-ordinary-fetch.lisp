(in-package "SV")
(include-book "source-pre-head-observed-array-reads"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-bank-row-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-required-read-membership-enables-its-ordinary-control-row
  (implies (and (member-equal key (s03-ordinary-reference-read-keys bank (cddr instruction) indexes))
                (s03-ordinary-scratch-controls-match-transaction-keys-p bank controls 0 1 0 instruction indexes))
    (equal (car controls) 1))
  :hints (("Goal"
           :in-theory (union-theories '(s03-ordinary-scratch-controls-match-transaction-keys-p
                                        member-equal endp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-required-ordinary-source-fetch-enables-the-selected-physical-read
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (row (s03-ordinary-reference-bank-row bank))
       (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
       (instruction (nth pc *s14-pc-insns*))
       (controls (s03-pre-head-ordinary-scratch-controls row pc 0 1 0 (s03-pre-head-address-bindings pre))))
    (implies (and row (natp pc) (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (member-equal key (s03-ordinary-reference-read-keys bank (cddr instruction) indexes)))
      (equal (car controls) 1)))
  :hints (("Goal"
           :use ((:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit (age 0))
                 (:instance stories260k-fit03-every-live-ordinary-scratch-port-addresses-its-reference-transaction-keys
                            (age 0) (live 1) (store 0)
                            (token (s03-head-contact "token_operand"
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (arg0 (s03-head-contact "arg0"
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))
                 (:instance s03-required-read-membership-enables-its-ordinary-control-row
                            (instruction (nth pc *s14-pc-insns*))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
                            (controls (s03-pre-head-ordinary-scratch-controls (s03-ordinary-reference-bank-row bank) pc 0 1 0
                                       (s03-pre-head-address-bindings
                                         (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-scratch-address-environment (:e equal) (:e bitp))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-an-ordinary-model-row-has-no-scalar-latch
  (implies (s03-ordinary-reference-bank-row bank)
    (not (cadddr (assoc-equal bank *s14-model-banks*))))
  :hints (("Goal"
           :in-theory (enable s03-ordinary-reference-bank-row assoc-equal)
           :do-not-induct t))))

(local (defthmd s03-an-enabled-ordinary-fetch-is-selected-from-the-combined-memory-rows
  (b* ((row (s03-ordinary-reference-bank-row bank))
       (model (assoc-equal bank *s14-model-banks*))
       (operand (cadr (assoc-equal bank *s14-operand-ports*)))
       (address (cadr (assoc-equal bank *s14-bank-address-ports*))))
    (implies (and row (equal (s260-core-pin (cadr model) pre) 1))
      (equal (assoc-equal bank (s260-source-access-rows nil pre post))
             (list bank (s260-address-from-pins bank (s260-core-pin address pre))
                   (s260-pin-word (s260-core-pin operand post) (cadr row) t)))))
  :hints (("Goal"
           :use (s03-the-fourteen-ordinary-bank-rows-use-their-exact-observer-fields
                 s03-an-ordinary-model-row-has-no-scalar-latch
                 (:instance s03-a-selected-array-read-lane-is-the-actual-observed-bank-row
                            (banks *s14-model-banks*)
                            (rest (append (s260-kv-half-row :kc "kc_mem_bank" 0 nil pre post)
                                          (s260-kv-half-row :kc "kc_mem_bank" 1 nil pre post)
                                          (s260-kv-half-row :vc "vc_mem_bank" 0 nil pre post)
                                          (s260-kv-half-row :vc "vc_mem_bank" 1 nil pre post)
                                          (s260-tape-row nil pre post) (s260-rom-rows pre post)))))
           :in-theory (union-theories '(s260-source-access-rows car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-physical-ordinary-fetch-row-selects-the-marked-reference-key-and-signed-word
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (row (s03-ordinary-reference-bank-row bank))
       (instruction (nth pc *s14-pc-insns*))
       (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
       (word (acl2::tp-read key ram nil nil)))
    (implies (and row (natp pc) (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (member-equal key (s03-ordinary-reference-read-keys bank (cddr instruction) indexes))
                  (acl2::s14-ready-scratch-args (cddr instruction) indexes marks)
                  (s03-marked-ordinary-banks-agree-p prior ram marks)
                  (signed-byte-p (cadr row) word))
      (equal (assoc-equal bank (s260-source-access-rows nil observed-pre observed-post))
             (list bank key word))))
  :hints (("Goal"
           :use ((:instance s03-a-required-ordinary-source-fetch-enables-the-selected-physical-read
                            (common (s260-source-configuration)))
                 s03-the-actual-array-read-probes-project-the-fitted-enable-address-and-captured-word
                 (:instance stories260k-fit03-a-released-intake-clock-reads-the-selected-marked-ordinary-reference-key-from-the-physical-array
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-released-ready-intake-carries-the-reference-bits-for-every-requested-ordinary-operand
                            (common (s260-source-configuration)))
                 (:instance s03-an-ordinary-physical-port-address-agrees-with-the-decoded-reference-key
                            (flat (s03-ordinary-scratch-intake-address bank pc
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width (cadr (s03-ordinary-reference-bank-row bank)))
                            (word (acl2::tp-read key ram nil nil)))
                 s03-the-fourteen-ordinary-bank-rows-use-their-exact-observer-fields
                 (:instance s03-an-enabled-ordinary-fetch-is-selected-from-the-combined-memory-rows
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                      (s03-source-edge-environment prior pin (s260-source-configuration))
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration))))
                                      (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                      (s03-source-edge-environment prior pin (s260-source-configuration))
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration))))
                                      (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-ordinary-scratch-intake-address car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
