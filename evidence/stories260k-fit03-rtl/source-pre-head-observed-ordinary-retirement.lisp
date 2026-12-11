(in-package "SV")
(include-book "source-pre-head-observed-array-writes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-an-ordinary-write-row-uses-its-declared-bank-ports-and-word-width
  (let ((row (s03-ordinary-reference-bank-row bank))
        (model (assoc-equal bank *s14-model-banks*))
        (operand (assoc-equal bank *s14-operand-ports*)))
    (implies row
      (and (member-equal row *s260-local-arrays*)
           (consp model) (equal (car model) bank) (not (cadddr model))
           (not (member-equal bank '(:kc :vc)))
           (equal (caddr operand) (cadr row)) (posp (cadr row)) (<= (cadr row) 64))))
  :hints (("Goal"
           :in-theory (enable s03-ordinary-reference-bank-row assoc-equal member-equal)
           :do-not-induct t))))

(local (defthmd s03-an-ordinary-observer-lane-is-unchanged-by-an-empty-tail
  (equal (append (s260-observed-lane enable bank address value) nil)
         (s260-observed-lane enable bank address value))
  :hints (("Goal"
           :in-theory (union-theories '(s260-observed-lane binary-append car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-ordinary-single-bank-write-row-uses-the-actual-enable-address-and-result
  (b* ((row (s03-ordinary-reference-bank-row bank))
       (model (assoc-equal bank *s14-model-banks*))
       (ports (assoc-equal bank *s14-bank-address-ports*)))
    (implies row
      (equal (s260-local-bank-rows (list model) t pre post)
             (s260-observed-lane (s260-core-pin (caddr model) pre) bank
               (s260-address-from-pins bank (s260-core-pin (caddr ports) pre))
               (s260-pin-word (s260-core-pin "result" pre) (cadr row) t)))))
  :hints (("Goal"
           :use (s03-an-ordinary-write-row-uses-its-declared-bank-ports-and-word-width)
           :in-theory (union-theories '(s260-local-bank-rows car-cons cdr-cons (:e binary-append)
                                        s03-an-ordinary-observer-lane-is-unchanged-by-an-empty-tail
                                        (:e equal) (:e endp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-actual-result-bus-is-unshadowed-by-the-observer
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-core-pin "result" observed-pre) (s03-head-contact "result" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin s03-head-contact
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-ordinary-written-value-decodes-directly-from-the-sixty-four-bit-result
  (implies (and (posp width) (<= width 64) (signed-byte-p width value))
    (equal (s260-pin-word (loghead 64 value) width t) value))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                              bitops::loghead-of-loghead-2 bitops::cancel-loghead-under-logext
                              acl2::logext-identity acl2::loghead-identity)
           :do-not-induct t))))

(local (defthmd s03-a-typed-ordinary-write-control-picks-out-only-its-reference-destination
  (b* ((dst (acl2::tp-address (cadr instruction) indexes))
       (write-address (cadddr controls)))
    (implies (and (s03-ordinary-reference-bank-row bank)
                  (implies (eq bank (car dst))
                    (s03-ordinary-scratch-controls-fit-p (s03-ordinary-reference-bank-row bank) controls))
                  (s03-ordinary-scratch-controls-match-transaction-keys-p bank controls age 1 1 instruction indexes))
      (and (equal (caddr controls) (if (eq bank (car dst)) 1 0))
           (implies (eq bank (car dst))
             (equal (s260-address-from-pins bank write-address) dst)))))
  :hints (("Goal"
           :use ((:instance s03-an-ordinary-physical-port-address-agrees-with-the-decoded-reference-key
                            (flat (cadddr controls))))
           :in-theory (union-theories '(s03-ordinary-scratch-controls-fit-p
                                        s03-ordinary-scratch-controls-match-transaction-keys-p
                                        unsigned-byte-p integer-range-p natp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-actual-ordinary-retirement-bank-reports-only-the-selected-reference-write
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (dst (acl2::tp-address (cadr (nth pc *s14-pc-insns*))
              (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
       (row (s03-ordinary-reference-bank-row bank))
       (model (assoc-equal bank *s14-model-banks*)))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
                  (implies (eq bank (car dst))
                    (and (signed-byte-p (cadr row) value)
                         (equal (s03-head-contact "result" pre) (loghead 64 value)))))
      (equal (s260-local-bank-rows (list model) t observed-pre observed-post)
             (if (eq bank (car dst)) (list (list bank dst value)) nil))))
  :hints (("Goal"
           :use (s03-an-ordinary-write-row-uses-its-declared-bank-ports-and-word-width
                 s03-the-observed-ordinary-array-write-enable-and-address-are-the-physical-retirement-ports
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (common (s260-source-configuration)))
                 (:instance s03-the-measured-ordinary-scratch-row-is-typed-on-every-released-live-pre-head-clock
                            (row (s03-ordinary-reference-bank-row bank)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-live-ordinary-scratch-port-addresses-its-reference-transaction-keys
                            (live 1) (store 1)
                            (token (s03-head-contact "token_operand"
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))
                            (arg0 (s03-head-contact "arg0"
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 (:instance s03-a-typed-ordinary-write-control-picks-out-only-its-reference-destination
                            (instruction (nth pc *s14-pc-insns*))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
                            (controls (s03-pre-head-ordinary-scratch-controls (s03-ordinary-reference-bank-row bank)
                                        pc age 1 1 (s03-pre-head-address-bindings
                                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                      prior pin (s260-source-configuration))))))))
                 (:instance s03-an-ordinary-written-value-decodes-directly-from-the-sixty-four-bit-result
                            (width (cadr (s03-ordinary-reference-bank-row bank))))
                 (:instance s03-the-actual-result-bus-is-unshadowed-by-the-observer
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-an-ordinary-single-bank-write-row-uses-the-actual-enable-address-and-result
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                  (s03-source-edge-environment prior pin (s260-source-configuration))
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                  (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                  (s03-source-edge-environment prior pin (s260-source-configuration))
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                  (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-scratch-address-environment s260-observed-lane
                                          (:e bitp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
