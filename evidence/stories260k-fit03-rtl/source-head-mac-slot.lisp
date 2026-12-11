(in-package "SV")
(include-book "source-head-mac-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-mac-accumulator-holds-on-the-intervening-nonissue-clock
  (implies (unsigned-byte-p 64 acc)
    (equal (nth 4 (s260-pipeline-values :multiply-inputs (list 0 1 1 6 a b c act coeff x y acc))) acc))
  :rule-classes nil))

(defthmd s03-head-mac-register-contact-positions
  (let ((words (s03-measured-paths *s03-head-mac-saved-paths* sample)))
    (and (equal (nth 3 words) (s03-head-contact "activation" sample))
         (equal (nth 4 words) (s03-head-contact "coefficient" sample))
         (equal (nth 5 words) (s03-head-contact "accumulator" sample))
         (equal (nth 6 words) (s03-head-contact "product" sample))
         (equal (nth 7 words) (s03-head-contact "mac_value" sample))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact nth))))

(defthm stories260k-fit03-the-mac-issue-clock-saves-the-measured-accumulator-coefficient-and-activation
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (out (s03-physical-head-mac-registers next)))
    (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) (unsigned-byte-p 64 c)
                  (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
                         (list 1 1 1 6 a b c act coeff x y acc)))
      (equal (list (nth 3 out) (nth 4 out) (nth 5 out))
             (list (loghead 16 c) (loghead 10 b) a))))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance stories260k-fit03-measured-trained-mac-issue-captures-the-three-operands
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-head-mac-register-contact-positions
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths
                                       (:e s260-pipeline-outputs) nth (:e zp) (:e binary-+)
                                       car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-mac-product-clock-saves-the-lane-product-and-keeps-the-accumulator
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (out (s03-physical-head-mac-registers next)))
    (implies (and (unsigned-byte-p 26 narrow) (unsigned-byte-p 64 acc)
                  (equal (s03-measured-paths (s260-pipeline-inputs :product) pre)
                         (list 1 3 1 1 narrow x y old))
                  (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
                         (list 0 1 1 6 a b c act coeff x y acc)))
      (equal (list (nth 6 out) (nth 5 out))
             (list (loghead 64 (logext 26 narrow)) acc))))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 s03-mac-accumulator-holds-on-the-intervening-nonissue-clock
                 (:instance stories260k-fit03-measured-trained-multiply-clock-registers-the-lane-product
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :multiply-inputs) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-head-mac-register-contact-positions
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths member-equal
                                       (:e member-equal) (:e s260-pipeline-outputs) nth (:e zp) (:e binary-+)
                                       car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-mac-accumulation-clock-saves-the-sum-of-its-measured-operands
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (out (s03-physical-head-mac-registers next)))
    (implies (and (unsigned-byte-p 64 acc) (unsigned-byte-p 64 product)
                  (equal (s03-measured-paths (s260-pipeline-inputs :accumulate) pre)
                         (list 1 4 1 6 acc product old)))
      (equal (nth 7 out) (loghead 64 (+ acc product)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance stories260k-fit03-measured-trained-mac-adds-its-saved-accumulator-and-product
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-head-mac-register-contact-positions
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths
                                       (:e s260-pipeline-outputs) nth (:e zp) (:e binary-+)
                                       car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
