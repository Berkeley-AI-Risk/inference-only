(in-package "SV")
(include-book "source-pre-head-address-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-measured-pre-head-address-bindings-use-the-saved-cursor-coordinates
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc age i j k ell pos limit))
    (equal (s03-pre-head-address-bindings pre)
           (pairlis$ *s260-address-variables*
                     (list pc i j k ell pos (s03-head-contact "token_operand" pre)
                                            (s03-head-contact "arg0" pre)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-pre-head-address-bindings s03-measured-paths s03-head-contact
                                        (:e s260-address-input-paths) pairlis$ cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-physical-fetch-contacts-are-the-saved-pc-age-and-measured-live-bit
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                      (list 1 0 pc age i j k ell pos limit))
                (equal (s03-measured-paths '(("core" . "live")) pre) '(1)))
    (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv & pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1))
           (equal (s03-pre-head-address-bindings pre)
                  (pairlis$ *s260-address-variables*
                            (list pc i j k ell pos (s03-head-contact "token_operand" pre)
                                                   (s03-head-contact "arg0" pre)))))))
  :hints (("Goal"
           :use (stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin))
                 (:instance stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
                            (env (s03-source-edge-environment prior pin common))
                            (op (car (s14-progress-decode pc pos))))
                 (:instance s03-the-measured-pre-head-address-bindings-use-the-saved-cursor-coordinates
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-the-physical-fetch-contacts-are-the-saved-pc-age-and-measured-live-bit
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
