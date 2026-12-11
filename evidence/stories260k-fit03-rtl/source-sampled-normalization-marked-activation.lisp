(in-package "SV")
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-activation-type"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-normalization-cache-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/sets" :dir :system))

(local (defthmd s03-membership-of-a-cache-key-implies-membership-of-its-bank
  (implies (member-equal key keys)
    (member-equal (car key) (strip-cars keys)))
  :hints (("Goal" :induct (len keys)
           :in-theory (union-theories '(member-equal strip-cars len endp
                                        (:induction len) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-numerical-cache-disagreement-set-excludes-the-activation-bank
  (implies (subsetp-equal dirty acl2::*m5d-head-writes*)
    (not (member-equal (cons '(:x) lane) dirty)))
  :hints (("Goal"
           :use ((:instance acl2::subsetp-member
                            (acl2::a (cons '(:x) lane)) (acl2::x dirty)
                            (acl2::y acl2::*m5d-head-writes*))
                 (:instance s03-membership-of-a-cache-key-implies-membership-of-its-bank
                            (key (cons '(:x) lane)) (keys acl2::*m5d-head-writes*)))
           :in-theory (union-theories '(car-cons (:e member-equal) (:e strip-cars))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-reference-x-lane-read-is-the-integer-in-its-indexed-bank
  (equal (acl2::tp-read (list :x lane) ram rom tape)
         (ifix (acl2::m5d-lookup (cons '(:x) lane) ram)))
  :hints (("Goal" :in-theory (enable acl2::tp-read acl2::m5d-lookup acl2::butlast
                                      acl2::last acl2::take)
           :do-not-induct t))))

(local (defthmd s03-a-clean-activation-lane-has-the-same-value-in-two-related-reference-memories
  (implies (and (subsetp-equal dirty acl2::*m5d-head-writes*) (acl2::m5d-agree dirty ram shadow))
    (equal (acl2::tp-read (list :x lane) ram nil nil)
           (acl2::tp-read (list :x lane) shadow rom tape)))
  :hints (("Goal"
           :use (s03-the-numerical-cache-disagreement-set-excludes-the-activation-bank
                 (:instance acl2::m5d-agree-necc
                            (acl2::key (cons '(:x) lane)) (acl2::a ram) (acl2::b shadow)
                            (acl2::dirty dirty)))
           :in-theory (union-theories '(s03-a-reference-x-lane-read-is-the-integer-in-its-indexed-bank
                                        (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-marked-physical-final-activation-lane-matches-the-fresh-shadow
  (implies (and (unsigned-byte-p 6 lane) (consp tape)
                (acl2::s14-word-defined (list :x lane) marks)
                (s03-marked-ordinary-banks-agree-p prior ram marks)
                (subsetp-equal dirty acl2::*m5d-head-writes*)
                (acl2::m5d-agree dirty ram
                  (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)))
    (b* ((x (acl2::tp-read (list :x lane)
                 (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)
                 (acl2::stories260k-fixed-rom) tape)))
      (and (signed-byte-p 16 x)
           (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))))
  :hints (("Goal"
           :use ((:instance s03-marked-ordinary-banks-agree-p-necc
                            (saved prior) (bank-address (cons :x lane)))
                 (:instance s03-a-clean-activation-lane-has-the-same-value-in-two-related-reference-memories
                            (shadow (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape))
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::stories260k-fit03-every-fresh-final-activation-is-a-signed-sixteen-bit-word
                            (acl2::lane lane) (acl2::tape tape)))
           :in-theory (union-theories '(s03-marked-ordinary-scratch-word-agrees-p
                                        s03-ordinary-reference-address-from-flat
                                        s03-saved-ordinary-scratch-word s03-physical-pre-normalization-x-word
                                        unsigned-byte-p integer-range-p natp
                                        car-cons cdr-cons (:e member-eq) (:e s03-ordinary-reference-bank-row)
                                        (:e consp) (:e equal) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
