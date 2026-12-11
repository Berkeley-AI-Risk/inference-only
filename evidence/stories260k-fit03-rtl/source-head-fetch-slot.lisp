(in-package "SV")
(include-book "source-head-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-fit03-weight-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-head-weight-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-tied-weight-address-cut-uses-the-measured-released-slot-coordinate
  (implies (and (s03-released-tied-logit-clock-p pre age row col)
                (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre)
                       (list (if (equal age 2) 1 0) 1 1 6 1 age)))
    (equal (s03-measured-paths *s03-weight-address-control-input-paths* pre)
           (list 99 age row col (s03-head-contact "ell" pre) 1
                 (s03-head-contact "token_operand" pre))))
  :hints (("Goal" :in-theory (enable s03-released-tied-logit-clock-p s03-released-head-state-p
                                     s03-measured-paths s03-head-contact)))))

(defthmd s03-a-released-tied-logit-slot-reads-its-coefficient-only-at-age-zero
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (s03-released-tied-logit-clock-p pre age row col)
      (equal (s03-measured-paths *s03-weight-read-physical-paths* pre)
             (list (if (equal age 0) 1 0) (+ (* 64 row) col) (s03-head-contact "weight_q" pre)))))
  :hints (("Goal"
           :use (s03-released-tied-logit-clock-has-the-active-pipeline-controls
                 (:instance s03-the-tied-weight-address-cut-uses-the-measured-released-slot-coordinate
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance stories260k-fit03-measured-tied-logit-weight-fetch-uses-the-vocabulary-row-and-activation-column
                            (column col) (live 1)
                            (len-layer (s03-head-contact "ell" (mv-nth 1 (s03-work-edge env))))
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (e/d (s03-released-tied-logit-clock-p s03-measured-paths s03-head-contact)
                           (svex-env-lookup s03-work-edge unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-tied-vocabulary-coefficient-address-fits-the-shared-rom
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 col))
    (and (natp (+ (* 64 row) col)) (< (+ (* 64 row) col) 260032)))
  :hints (("Goal" :in-theory (enable natp unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-the-first-released-tied-logit-clock-fetches-the-three-actual-mac-inputs
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv after pre &) (s03-work-edge env))
       (values (s03-physical-head-mac-registers after))
       (address (+ (* 64 row) col)))
    (implies (s03-released-tied-logit-clock-p pre 0 row col)
      (equal (list (nth 0 values) (nth 1 values) (nth 2 values))
             (list (s03-physical-logit-row row env)
                   (loghead 10 (nth address (s260-trained-rom-words :weights)))
                   (s03-physical-final-normalization-word col env)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                            (common (s260-source-configuration)))
                 (:instance s03-a-released-tied-logit-slot-reads-its-coefficient-only-at-age-zero
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))) (age 0))
                 s03-the-tied-vocabulary-coefficient-address-fits-the-shared-rom
                 stories260k-fit03-the-configured-weight-port-clocks-the-trained-coefficient-from-every-legal-address
                 (:instance stories260k-fit03-a-released-head-clock-updates-only-the-selected-dot-row-and-reads-its-saved-dot-and-activation
                            (pc 99) (age 0) (column col) (logit-probe row) (norm-probe col)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (e/d (s03-released-tied-logit-clock-p s03-measured-paths s03-head-contact nth)
                           (svex-env-lookup s03-work-edge s03-physical-head-mac-registers
                            s03-physical-logit-row s03-physical-final-normalization-word
                            unsigned-byte-p integer-range-p loghead))))
  :rule-classes nil)
