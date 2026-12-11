(in-package "SV")
(include-book "source-final-normalization-activation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-flow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-bank-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-decoded-normalization-memory-tuple-projects-the-retirement-contact
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age lane 0 1 store))
    (and (equal (s03-head-contact "pc" pre) pc) (equal (s03-head-contact "store" pre) store)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-a-defined-denominator-already-fits-its-48-bit-register
  (implies (unsigned-byte-p 48 word)
    (equal (4vec-concat 48 word 0) word))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity)))))

(local (defthmd s03-the-domain-of-a-canonical-final-normalization-cursor-types-its-memory-address-and-age
  (implies (and (member-equal pc '(90 91 92 93 94 95 96 97))
                (s14-progress-domain (list 1 0 pc age lane 0 0 0 pos pos))
                (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age lane 0 0 0 pos pos)))
    (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98)
         (unsigned-byte-p 7 age) (unsigned-byte-p 6 lane)))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 0 pos pos)))
                 (:instance s03-a-reached-final-normalization-cursor-is-a-six-bit-lane-with-one-fixed-tape-position
                            (saved prior)))
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons
                                        member-equal (:e equal) (:e <) (:e unsigned-byte-p) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-final-normalization-edge-preserves-unwritten-normalized-lanes-and-the-available-denominator
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(90 91 92 93 94 95 96 97))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (implies (and (unsigned-byte-p 6 probe)
                         (not (and (equal pc 97) (equal age 7) (equal probe lane))))
                    (equal (s03-physical-final-normalization-word probe next)
                           (s03-physical-final-normalization-word probe prior)))
           (implies (and (unsigned-byte-p 48 den) (not (member-equal pc '(92 93))))
                    (equal (nth 1 (s03-normalization-scalars t next)) den)))))
  :hints (("Goal"
           :use (s03-the-domain-of-a-canonical-final-normalization-cursor-types-its-memory-address-and-age
                 (:instance stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word (probe 0))
                 (:instance s03-the-decoded-normalization-memory-tuple-projects-the-retirement-contact
                            (store (if (equal age (if (member-equal pc '(93 96)) 127 7)) 1 0))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-final-normalization-bank-is-written-only-on-a-retiring-saturation-clock (column 0))
                 stories260k-fit03-the-final-normalization-scalar-stores-write-the-measured-result-and-frame-other-words
                 (:instance s03-a-defined-denominator-already-fits-its-48-bit-register
                            (word (nth 1 (s03-normalization-scalars t prior)))))
           :in-theory (union-theories '(member-equal nth car-cons cdr-cons (:e zp) (:e binary-+)
                                        (:e bitp) (:e unsigned-byte-p) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
