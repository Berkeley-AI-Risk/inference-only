(in-package "SV")
(include-book "source-head-active-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-head-contact (name pre)
  (svex-env-lookup (make-svar :name (cons "core" name)) pre))

(defund s03-released-head-state-p (pre pc age row column)
  (and (equal (s03-measured-paths *s03-head-cursor-paths* pre) (list 1 pc age row column 0))
       (equal (s03-head-contact "rst_n" pre) 1)
       (equal (s03-head-contact "cancel" pre) 0)
       (equal (s03-head-contact "fault" pre) 0)))

(local (defthmd s03-head-decoder-input-is-the-observed-pc
  (equal (svex-env-lookup "pc"
           (pairlis$ *s03-service-head-decode-inputs* (s03-measured-paths *s03-service-head-decode-input-paths* pre)))
         (s03-head-contact "pc" pre))
  :hints (("Goal" :in-theory (enable s03-head-contact s03-measured-paths svex-env-lookup svex-env-fix)))))

(local (defthmd s03-released-head-state-identifies-the-measured-program-counter
  (implies (s03-released-head-state-p pre pc age row column)
    (equal (s03-head-contact "pc" pre) pc))
  :hints (("Goal" :in-theory (enable s03-released-head-state-p s03-head-contact s03-measured-paths)))))

(defthmd s03-released-head-contacts-use-the-two-fixed-decodes
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-released-head-state-p pre pc age row column) (or (equal pc 98) (equal pc 99)))
      (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre)
             (if (equal pc 98) '(0 98 1 512 1 1 0) '(6 99 1 512 64 1 1)))))
  :hints (("Goal"
           :use (stories260k-fit03-source-head-decode-contacts-give-the-clear-and-tied-mac-dimensions
                 (:instance s03-head-decoder-input-is-the-observed-pc (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-released-head-state-identifies-the-measured-program-counter
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (theory 'minimal-theory))))

(local (defthmd s03-head-decode-determines-the-core-op
  (implies (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) (cons op dimensions))
    (equal (s03-head-contact "op" pre) op))
  :hints (("Goal" :in-theory (enable s03-head-contact s03-measured-paths)))))

(local (defthmd s03-released-head-state-determines-the-fast-control-inputs
  (implies (and (s03-released-head-state-p pre pc age row column) (equal (s03-head-contact "op" pre) op))
    (equal (s03-measured-paths *s03-head-physical-control-inputs* pre)
           (list age 1 0 0 (s03-head-contact "final_age" pre) row
                 (s03-head-contact "live" pre) op 1 (s03-head-contact "slow" pre))))
  :hints (("Goal" :in-theory (enable s03-released-head-state-p s03-head-contact s03-measured-paths)))))

(local (defthmd s03-normalize-observed-head-control-word
  (equal (4vec (4vec->upper (s03-head-contact name pre)) (4vec->lower (s03-head-contact name pre)))
         (s03-head-contact name pre))
  :hints (("Goal"
           :use ((:instance 4vec-elim (x (s03-head-contact name pre))))
           :in-theory (enable s03-head-contact)))))

(defund s03-bit-contact-components-fit-p (name pre)
  (and (bitp (4vec->upper (s03-head-contact name pre))) (bitp (4vec->lower (s03-head-contact name pre)))))

(defthmd s03-released-head-contacts-fix-the-retirement-clock
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (or (equal pc 98) (equal pc 99)) (s03-released-head-state-p pre pc age row column)
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row)
                  (s03-bit-contact-components-fit-p "live" pre)
                  (s03-bit-contact-components-fit-p "slow" pre)
                  (s03-bit-contact-components-fit-p "final_age" pre))
      (let ((retire (if (equal age 7) 1 0)))
        (equal (s03-measured-paths *s03-head-physical-control-outputs* pre) (list 1 0 retire retire row)))))
  :hints (("Goal"
           :use (s03-released-head-contacts-use-the-two-fixed-decodes
                 (:instance s03-head-decode-determines-the-core-op
                            (pre (mv-nth 1 (s03-work-edge env))) (op (if (equal pc 98) 0 6))
                            (dimensions (if (equal pc 98) '(98 1 512 1 1 0) '(99 1 512 64 1 1))))
                 (:instance s03-released-head-state-determines-the-fast-control-inputs
                            (pre (mv-nth 1 (s03-work-edge env))) (op (if (equal pc 98) 0 6)))
                 (:instance stories260k-fit03-physical-live-head-instructions-retire-on-the-eighth-clock
                            (op (if (equal pc 98) 0 6))
                            (live-upper (4vec->upper (s03-head-contact "live" (mv-nth 1 (s03-work-edge env)))))
                            (live-lower (4vec->lower (s03-head-contact "live" (mv-nth 1 (s03-work-edge env)))))
                            (slow-upper (4vec->upper (s03-head-contact "slow" (mv-nth 1 (s03-work-edge env)))))
                            (slow-lower (4vec->lower (s03-head-contact "slow" (mv-nth 1 (s03-work-edge env)))))
                            (retire-upper (4vec->upper (s03-head-contact "final_age" (mv-nth 1 (s03-work-edge env)))))
                            (retire-lower (4vec->lower (s03-head-contact "final_age" (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-bit-contact-components-fit-p s03-normalize-observed-head-control-word
                                       (:e cons) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s03-released-head-contacts-have-no-bad-instruction-or-result
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (or (equal pc 98) (equal pc 99)) (s03-released-head-state-p pre pc age row column))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-released-head-contacts-use-the-two-fixed-decodes
                 stories260k-fit03-the-physical-logit-clear-and-tied-mac-cannot-raise-a-core-fault
                 (:instance s03-head-decode-determines-the-core-op
                            (pre (mv-nth 1 (s03-work-edge env))) (op (if (equal pc 98) 0 6))
                            (dimensions (if (equal pc 98) '(98 1 512 1 1 0) '(99 1 512 64 1 1)))))
           :in-theory (union-theories '(s03-head-contact (:e cons) (:e equal)) (theory 'minimal-theory)))))

(defund s03-observed-head-cursor-inputs (pre pc age row column)
  (s03-active-head-inputs pc age row column (s03-head-contact "ell" pre)
                          (s03-head-contact "last_q" pre) (s03-head-contact "pos" pre)
                          (s03-head-contact "start" pre)))

(local (defthmd s03-cursor-inputs-follow-from-the-head-gate-and-decode-probes
  (implies (and (s03-released-head-state-p pre pc age row column)
                (or (equal pc 98) (equal pc 99))
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre)
                       (if (equal pc 98) '(0 98 1 512 1 1 0) '(6 99 1 512 64 1 1)))
                (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
                (equal (s03-measured-paths *s03-head-physical-control-outputs* pre)
                       (let ((retire (if (equal age 7) 1 0))) (list 1 0 retire retire row))))
    (equal (s03-measured-paths *s03-head-cursor-pre-paths* pre)
           (s03-observed-head-cursor-inputs pre pc age row column)))
  :hints (("Goal"
           :in-theory (enable s03-observed-head-cursor-inputs s03-active-head-inputs
                              s03-released-head-state-p s03-head-contact s03-measured-paths)))))

(defthmd s03-the-released-head-contacts-determine-the-cursor-clock-inputs
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-released-head-state-p pre pc age row column)
                  (or (equal pc 98) (equal pc 99))
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row)
                  (s03-bit-contact-components-fit-p "live" pre)
                  (s03-bit-contact-components-fit-p "slow" pre)
                  (s03-bit-contact-components-fit-p "final_age" pre))
      (equal (s03-measured-paths *s03-head-cursor-pre-paths* pre)
             (s03-observed-head-cursor-inputs pre pc age row column))))
  :hints (("Goal"
           :use (s03-released-head-contacts-use-the-two-fixed-decodes
                 s03-released-head-contacts-fix-the-retirement-clock s03-released-head-contacts-have-no-bad-instruction-or-result
                 (:instance s03-cursor-inputs-follow-from-the-head-gate-and-decode-probes
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (theory 'minimal-theory))))
