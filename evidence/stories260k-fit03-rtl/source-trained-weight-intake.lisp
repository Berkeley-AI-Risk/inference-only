(in-package "SV")
(include-book "source-trained-weight-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-weight-register-path* '(("core" . "weight_q")))

(local (defthmd s03-the-pre-clock-training-port-projects-its-enable-address-and-held-word
  (equal (s03-measured-paths *s03-weight-read-physical-paths* pre)
         (list (s03-head-contact "weight_read" pre)
               (s03-head-contact "weight_addr" pre)
               (s03-head-contact "weight_q" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-cropping-a-defined-trained-weight-to-ten-bits-keeps-the-physical-word
  (implies (unsigned-byte-p 10 word) (equal (4vec-zero-ext 10 word) word))
  :hints (("Goal"
           :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val)))))

(defthmd s03-a-clock-with-the-measured-weight-read-disabled-preserves-the-defined-weight-register
  (b* (((mv & pre post) (s03-work-edge env))
       (word (s03-head-contact "weight_q" pre)))
    (implies (and (equal (s03-head-contact "weight_read" pre) 0) (unsigned-byte-p 10 word))
      (equal (s03-measured-paths *s03-weight-register-path* post) (list word))))
  :hints (("Goal"
           :use (s03-fit03-physical-weight-pre-read-selects-the-source-image
                 (:instance s03-the-pre-clock-training-port-projects-its-enable-address-and-held-word
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s260-weight-read-or-hold
                            (en 0) (m (svex-env-lookup *s03-weight-rom-port* env))
                            (a (s03-head-contact "weight_addr" (mv-nth 1 (s03-work-edge env))))
                            (old (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-cropping-a-defined-trained-weight-to-ten-bits-keeps-the-physical-word
                            (word (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(s03-weight-clock-values s03-head-contact s03-measured-paths
                                        (:e svar) (:e bitp) 4vec-p-of-svex-env-lookup
                                        (:e pairlis$) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-physical-weight-register-is-carried-between-adjacent-work-clocks
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment next next-pins common))))
    (equal (s03-head-contact "weight_q" pre)
           (car (s03-measured-paths *s03-weight-register-path* post))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-weight-register-path*))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-weight-register-path*) (pins next-pins)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-measured-paths s03-head-contact
                                        (:e s03-contact-saved-state-check-p) (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-cropped-coefficient-readback-is-a-defined-ten-bit-word
  (implies (equal readback (list (loghead 10 value)))
    (unsigned-byte-p 10 (car readback)))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(defthm stories260k-fit03-a-trained-weight-fetch-and-disabled-wait-clock-deliver-the-reference-coefficient-to-issue
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (key (s03-pre-head-trained-weight-key pc lane column ell token))
       (weight (acl2::tp-read key ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
                  (unsigned-byte-p 10 lane) (unsigned-byte-p 10 column) (unsigned-byte-p 3 ell)
                  (implies (equal pc 94) (equal ell 0))
                  (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key))
                  (equal (s03-head-contact "pc" fetch) pc)
                  (equal (s03-pre-head-address-bindings fetch)
                         (pairlis$ *s260-address-variables* (list pc lane column k ell pos token arg0)))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) (list pc 0 1))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* wait) (list pc 1 1)))
      (and (signed-byte-p 10 weight)
           (equal (s03-head-contact "weight_q" issue) (loghead 10 weight)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-measured-pre-head-weight-fetch-delivers-the-reference-word-at-the-selected-coordinate
                            (pins fetch-pin))
                 (:instance stories260k-fit03-the-measured-pre-head-weight-port-is-enabled-only-at-the-actual-trained-fetch-sites
                            (age 0) (live 1)
                            (env (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                 (:instance stories260k-fit03-the-measured-pre-head-weight-port-is-enabled-only-at-the-actual-trained-fetch-sites
                            (age 1) (live 1)
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                                           prior fetch-pin (s260-source-configuration))))
                                  wait-pin (s260-source-configuration))))
                 (:instance s03-the-pre-clock-training-port-projects-its-enable-address-and-held-word
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                          (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                                                   prior fetch-pin (s260-source-configuration))))
                                          wait-pin (s260-source-configuration))))))
                 (:instance s03-a-clock-with-the-measured-weight-read-disabled-preserves-the-defined-weight-register
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                                           prior fetch-pin (s260-source-configuration))))
                                  wait-pin (s260-source-configuration))))
                 (:instance s03-the-physical-weight-register-is-carried-between-adjacent-work-clocks
                            (common (s260-source-configuration)) (pins fetch-pin) (next-pins wait-pin))
                 (:instance s03-the-cropped-coefficient-readback-is-a-defined-ten-bit-word
                            (value (acl2::tp-read (s03-pre-head-trained-weight-key pc lane column ell token)
                                                   ram (acl2::stories260k-fixed-rom) tape))
                            (readback (s03-measured-paths *s03-weight-register-path*
                                        (mv-nth 2 (s03-trained-work-edge prior fetch-pin)))))
                 (:instance s03-the-physical-weight-register-is-carried-between-adjacent-work-clocks
                            (common (s260-source-configuration)) (pins wait-pin) (next-pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                                             prior fetch-pin (s260-source-configuration)))))))
           :in-theory (union-theories '(s03-trained-work-edge member-equal (:e equal)
                                        (:e unsigned-byte-p) (:e bitp) (:e <) (:e binary-+)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
