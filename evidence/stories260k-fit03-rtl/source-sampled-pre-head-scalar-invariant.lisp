(in-package "SV")
(include-book "source-sampled-pre-head-scalar-agreement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun-sk s03-all-marked-scalars-agree-p (saved ram marks)
  (forall bank (s03-marked-scalar-agrees-p bank saved ram marks)))

(local (defthmd s03-an-unmarked-reference-scalar-allows-any-old-physical-word
  (s03-marked-scalar-agrees-p bank saved ram nil)
  :hints (("Goal" :in-theory (enable s03-marked-scalar-agrees-p acl2::s14-word-defined)))))

(defthm stories260k-fit03-a-new-plan-needs-no-agreement-of-old-named-scalar-words
  (s03-all-marked-scalars-agree-p saved ram nil)
  :hints (("Goal"
           :use ((:instance s03-an-unmarked-reference-scalar-allows-any-old-physical-word
                            (bank (s03-all-marked-scalars-agree-p-witness saved ram nil))))
           :expand ((s03-all-marked-scalars-agree-p saved ram nil))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defthm stories260k-fit03-a-released-matching-sampled-core-clock-preserves-all-marked-physical-scalars
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       (ram (acl2::tp-get :ram sampled))
       (ram-next (acl2::tp-get :ram sampled-next))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled marks)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
                  (implies retire (equal (s03-head-contact "result" pre) (loghead 64 value)))
                  (s03-all-marked-scalars-agree-p prior ram marks))
      (s03-all-marked-scalars-agree-p next ram-next marks-next)))
  :hints (("Goal"
           :use ((:instance s03-all-marked-scalars-agree-p-necc
                            (saved prior) (ram (acl2::tp-get :ram sampled))
                            (bank (s03-all-marked-scalars-agree-p-witness
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock rom sampled)))
                                   (acl2::s03-reference-clock-scratch-marks rom sampled marks))))
                 (:instance stories260k-fit03-a-released-matching-sampled-core-clock-preserves-each-marked-physical-scalar
                            (bank (s03-all-marked-scalars-agree-p-witness
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock rom sampled)))
                                   (acl2::s03-reference-clock-scratch-marks rom sampled marks)))))
           :expand ((s03-all-marked-scalars-agree-p
                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                     (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock rom sampled)))
                     (acl2::s03-reference-clock-scratch-marks rom sampled marks))
                    (:free (bank saved ram marks) (s03-marked-scalar-agrees-p bank saved ram marks)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
