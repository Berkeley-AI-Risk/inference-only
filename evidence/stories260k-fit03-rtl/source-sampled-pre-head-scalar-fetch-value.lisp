(in-package "SV")
(include-book "source-sampled-pre-head-scalar-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scalar-fetch-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-cropping-a-defined-scalar-operand-to-its-latch-width-keeps-its-word
  (implies (s03-scalar-bank-row bank)
    (let ((width (nth 4 (s03-scalar-bank-row bank))))
      (equal (4vec-concat width (loghead width word) 0) (loghead width word))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row 4vec-concat 4vec->upper 4vec->lower
                              4vec 2vec-p 2vec->val bitops::loghead-of-loghead-2)
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-scalar-fetch-latches-the-exact-marked-reference-word
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (row (s03-scalar-bank-row bank))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (key (list bank))
       (word (acl2::tp-read key ram nil nil)))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-uses-bank operands bank) (acl2::s14-word-defined key marks)
                  (s03-all-marked-scalars-agree-p prior ram marks))
      (equal (s03-selected-scalar-word bank (s03-saved-scalar-words nil next))
             (loghead (nth 4 row) word))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-pre-head-scalar-fetch-enable-selects-exactly-a-required-age-zero-source
                            (age 0))
                 (:instance stories260k-fit03-a-physical-scalar-operand-captures-or-holds-at-its-measured-fetch-enable
                            (pins pin))
                 (:instance s03-all-marked-scalars-agree-p-necc (saved prior))
                 (:instance s03-cropping-a-defined-scalar-operand-to-its-latch-width-keeps-its-word
                            (word (acl2::tp-read (list bank) ram nil nil))))
           :in-theory (union-theories '(s03-marked-scalar-agrees-p (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-after-intake-a-released-pre-head-clock-holds-the-latched-scalar-word
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (row (s03-scalar-bank-row bank))
       (captured (loghead (nth 4 row) word)))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (not (equal age 0))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-selected-scalar-word bank (s03-saved-scalar-words nil prior)) captured))
      (equal (s03-selected-scalar-word bank (s03-saved-scalar-words nil next)) captured)))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-pre-head-scalar-fetch-enable-selects-exactly-a-required-age-zero-source
                 (:instance stories260k-fit03-a-physical-scalar-operand-captures-or-holds-at-its-measured-fetch-enable
                            (pins pin))
                 s03-cropping-a-defined-scalar-operand-to-its-latch-width-keeps-its-word)
           :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
