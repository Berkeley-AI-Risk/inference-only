(in-package "SV")
(include-book "source-pre-head-observed-scalar-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-scalar-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-bank-row-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-fetch-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-observed-scalar-row-has-the-declared-latch-width-and-model-bank
  (let ((row (s03-scalar-bank-row bank)))
    (implies row
      (and (equal (assoc-equal bank *s14-model-banks*) row)
           (equal (caddr (assoc-equal bank *s14-operand-ports*)) (nth 4 row))
           (equal (car (cddddr row)) (nth 4 row))
           (posp (nth 4 row)) (cadddr row)
           (not (member-equal bank '(:kc :vc :unobserved-enable))))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row assoc-equal member-equal nth posp)
           :do-not-induct t))))

(local (defthmd s03-an-enabled-observed-scalar-read-row-is-selected-from-the-combined-memory-rows
  (let ((row (s03-scalar-bank-row bank))
        (operand (cadr (assoc-equal bank *s14-operand-ports*))))
    (implies (and row (equal (s260-common-enable (s260-port-values (s03-scalar-observer-fetch-paths bank) pre)) 1))
      (equal (assoc-equal bank (s260-source-access-rows nil pre post))
             (list bank (list bank) (s260-pin-word (s260-core-pin operand post) (nth 4 row) t)))))
  :hints (("Goal"
           :use (s03-the-observed-scalar-row-has-the-declared-latch-width-and-model-bank
                 (:instance s03-a-selected-scalar-read-lane-is-the-actual-observed-bank-row
                            (banks *s14-model-banks*)
                            (rest (append
                                   (s260-kv-half-row :kc "kc_mem_bank" 0 nil pre post)
                                   (s260-kv-half-row :kc "kc_mem_bank" 1 nil pre post)
                                   (s260-kv-half-row :vc "vc_mem_bank" 0 nil pre post)
                                   (s260-kv-half-row :vc "vc_mem_bank" 1 nil pre post)
                                   (s260-tape-row nil pre post) (s260-rom-rows pre post)))))
           :in-theory (union-theories '(s03-scalar-observer-fetch-paths s260-source-access-rows
                                        (:e equal) (:e not) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-physical-scalar-fetch-row-contains-the-ready-reference-scalar-key-and-word
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (row (s03-scalar-bank-row bank))
       (key (list bank))
       (word (acl2::tp-read key ram nil nil)))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-uses-bank (cddr (nth pc *s14-pc-insns*)) bank)
                  (acl2::s14-word-defined key marks)
                  (s03-all-marked-scalars-agree-p prior ram marks)
                  (signed-byte-p (nth 4 row) word))
      (equal (assoc-equal bank (s260-source-access-rows nil observed-pre observed-post))
             (list bank key word))))
  :hints (("Goal"
           :use (s03-the-observed-scalar-row-has-the-declared-latch-width-and-model-bank
                 (:instance stories260k-fit03-the-released-pre-head-scalar-fetch-enable-selects-exactly-a-required-age-zero-source
                            (age 0))
                 stories260k-fit03-a-released-scalar-fetch-latches-the-exact-marked-reference-word
                 (:instance s03-the-observed-scalar-fetch-enable-is-the-actual-source-fetch-control
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance s03-the-scalar-observer-reads-the-actual-next-operand-latch (pins pin))
                 (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width (nth 4 (s03-scalar-bank-row bank)))
                            (word (acl2::tp-read (list bank) ram nil nil)))
                 (:instance s03-an-enabled-observed-scalar-read-row-is-selected-from-the-combined-memory-rows
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin common)
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin common))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                              (s03-source-edge-environment prior pin common)
                                              (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))
                                              (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin common))))))))
           :in-theory (set-difference-theories
                        (union-theories '((:e bitp) (:e equal) car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
