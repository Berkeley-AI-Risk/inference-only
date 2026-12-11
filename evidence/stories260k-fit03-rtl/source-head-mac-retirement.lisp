(in-package "SV")
(include-book "source-head-mac-window"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-a-defined-saved-dot-sum-holds-after-the-accumulation-clock
  (implies (and (unsigned-byte-p 7 age) (or (equal age 5) (equal age 6))
                (unsigned-byte-p 64 word)
                (unsigned-byte-p 64 acc-upper) (unsigned-byte-p 64 acc-lower)
                (unsigned-byte-p 64 product-upper) (unsigned-byte-p 64 product-lower))
    (equal (s260-pipeline-values :accumulate
                                (list 1 age 1 6 (4vec acc-upper acc-lower)
                                      (4vec product-upper product-lower) word))
           (list word)))
  :rule-classes nil))

(local (defthmd s03-the-mac-hold-cut-uses-the-actual-prior-arithmetic-registers
  (implies (and (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre) (list 0 1 1 6 1 age))
                (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) saved))
    (equal (s03-measured-paths (s260-pipeline-inputs :accumulate) pre)
           (list 1 age 1 6 (nth 5 saved) (nth 6 saved) (nth 7 saved))))
  :hints (("Goal" :in-theory (enable s03-measured-paths nth s260-pipeline-inputs)))))

(local (defthmd s03-the-physical-accumulator-and-product-are-four-state-words
  (and (4vec-p (nth 5 (s03-physical-head-mac-registers prior)))
       (4vec-p (nth 6 (s03-physical-head-mac-registers prior))))
  :hints (("Goal" :in-theory (enable s03-physical-head-mac-registers svexlist-eval nth)))))

(local (defthmd s03-the-mac-pipeline-singleton-is-the-measured-result-contact
  (equal (s03-measured-paths '(("core" . "mac_value")) sample)
         (list (s03-head-contact "mac_value" sample)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact)))))

(defthm stories260k-fit03-two-interior-tied-mac-ages-preserve-the-saved-accumulated-result
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (saved (s03-physical-head-mac-registers prior))
       (acc (nth 5 saved)) (product (nth 6 saved)) (mac (nth 7 saved)))
    (implies (and (or (equal age 5) (equal age 6))
                  (s03-released-tied-logit-clock-p pre age row col)
                  (unsigned-byte-p 64 mac)
                  (unsigned-byte-p 64 (4vec->upper acc)) (unsigned-byte-p 64 (4vec->lower acc))
                  (unsigned-byte-p 64 (4vec->upper product)) (unsigned-byte-p 64 (4vec->lower product)))
      (equal (nth 7 (s03-physical-head-mac-registers next)) mac)))
  :hints (("Goal"
           :use (s03-the-physical-accumulator-and-product-are-four-state-words
                 stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-released-tied-logit-clock-has-the-active-pipeline-controls
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-mac-hold-cut-uses-the-actual-prior-arithmetic-registers
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-physical-head-mac-registers prior)))
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :accumulate) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-mac-pipeline-singleton-is-the-measured-result-contact
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-head-mac-register-contact-positions
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance 4vec-elim (x (nth 5 (s03-physical-head-mac-registers prior))))
                 (:instance 4vec-elim (x (nth 6 (s03-physical-head-mac-registers prior))))
                 (:instance s03-a-defined-saved-dot-sum-holds-after-the-accumulation-clock
                            (word (nth 7 (s03-physical-head-mac-registers prior)))
                            (acc-upper (4vec->upper (nth 5 (s03-physical-head-mac-registers prior))))
                            (acc-lower (4vec->lower (nth 5 (s03-physical-head-mac-registers prior))))
                            (product-upper (4vec->upper (nth 6 (s03-physical-head-mac-registers prior))))
                            (product-lower (4vec->lower (nth 6 (s03-physical-head-mac-registers prior))))))
           :in-theory (union-theories '((:e s260-pipeline-outputs) (:e member-equal) (:e equal) (:e not) (:e expt) (:e <) unsigned-byte-p integer-range-p
                                        nth car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
