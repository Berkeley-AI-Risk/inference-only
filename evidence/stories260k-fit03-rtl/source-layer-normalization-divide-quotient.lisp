(in-package "SV")
(include-book "source-pre-head-divider-result-bus"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-scalar-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-two-layer-rms-divider-instructions-decode-as-divide
  (implies (unsigned-byte-p 7 pos)
    (and (equal (car (s14-progress-decode 8 pos)) 9)
         (equal (car (s14-progress-decode 65 pos)) 9)))
  :rule-classes nil))

(local (defthmd s03-a-valid-layer-division-cursor-selects-opcode-nine-before-both-layer-rms-saturations
  (implies (and (member-equal pc '(8 65))
                (s14-progress-domain (list 1 0 pc age lane 0 0 ell pos limit)))
    (equal (car (s14-progress-decode pc pos)) 9))
  :hints (("Goal"
           :use (s03-the-two-layer-rms-divider-instructions-decode-as-divide
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit))))
           :in-theory (union-theories '(member-equal len true-listp nth car-cons cdr-cons
                                        (:e zp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-physical-layer-division-store-writes-a-and-keeps-the-defined-denominator
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal (s03-head-contact "pc" pre) '(8 65))
                  (equal (s03-head-contact "store" pre) 1)
                  (unsigned-byte-p 48 den)
                  (equal (s03-head-contact "result" pre) (loghead 64 quotient)))
      (and (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 quotient)))))
  :hints (("Goal"
           :use stories260k-fit03-layer-normalization-retirement-writes-only-the-decoded-physical-scalar
           :in-theory (e/d (member-equal nth 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val 4vec
                            logapp bitops::loghead-of-loghead-1 bitops::unsigned-byte-p-of-loghead
                            acl2::loghead-identity)
                           (svex-env-lookup s03-work-edge s03-normalization-scalars mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-the-retiring-layer-rms-divider-writes-the-reference-quotient-without-changing-the-denominator
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc 127 lane 0 0 ell pos limit))
       (before (s14-div-slot-state 127 x d (s14-div-cold iter neg zero divisor shift q remn value fault)))
       (quotient (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d))))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(8 65)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (posp d) (unsigned-byte-p 48 den)
                  (equal (s03-iterative-engine-saved :divider prior) before))
      (and (equal (s03-head-contact "result" pre) (loghead 64 quotient))
           (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 quotient))
           (equal (nth 1 (s03-normalization-scalars t next)) den))))
  :hints (("Goal"
           :use ((:instance s03-a-valid-layer-division-cursor-selects-opcode-nine-before-both-layer-rms-saturations (age 127))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin pins) (age 127) (i lane) (j 0) (k 0))
                 stories260k-fit03-the-selected-divider-retirement-result-bus-carries-the-reference-quotient-bits
                 (:instance s03-the-physical-layer-division-store-writes-a-and-keeps-the-defined-denominator
                            (quotient (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d))))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal posp (:e natp) (:e <) (:e equal) car-cons cdr-cons)
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
