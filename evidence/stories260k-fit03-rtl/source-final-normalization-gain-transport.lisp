(in-package "SV")
(include-book "source-final-normalization-gain-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-trained-gain-word-encoded-for-the-fitted-port-is-ten-bits
  (unsigned-byte-p 10 (loghead 10 gain))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd s03-the-measured-gain-coefficient-is-the-second-weighted-mac-register
  (equal (nth 1 (s03-measured-paths *s03-head-mac-saved-paths* sample))
         (s03-head-contact "weight_q" sample))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact nth) (svex-env-lookup))))))

(local (defthmd s03-the-physical-weight-read-word-is-a-saved-contact-in-each-clock
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-head-contact "weight_q" pre) (nth 1 (s03-physical-head-mac-registers prior)))
         (equal (s03-head-contact "weight_q" post) (nth 1 (s03-physical-head-mac-registers next)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-the-measured-gain-coefficient-is-the-second-weighted-mac-register
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-measured-gain-coefficient-is-the-second-weighted-mac-register
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-the-single-read-output-is-the-measured-weight-contact
  (equal (s03-measured-paths '(("core" . "weight_q")) sample)
         (list (s03-head-contact "weight_q" sample)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(defthm stories260k-fit03-the-trained-final-gain-fetch-and-hold-deliver-the-reference-coefficient-to-the-physical-issue-clock
  (b* (((mv after-fetch fetch &) (s03-trained-work-edge prior fetch-pin))
       ((mv after-wait waiting &) (s03-trained-work-edge after-fetch wait-pin))
       ((mv & issue &) (s03-trained-work-edge after-wait issue-pin))
       (gain (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (unsigned-byte-p 6 lane)
                  (equal (s03-measured-paths *s03-weight-address-control-input-paths* fetch) (list 94 0 lane column 0 1 token))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) '(94 1 1)))
      (equal (s03-head-contact "weight_q" issue) (loghead 10 gain))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-configured-final-normalization-gain-fetch-latches-the-trained-reference-coefficient
                            (pins fetch-pin))
                 (:instance stories260k-fit03-the-age-one-final-gain-clock-holds-the-preceding-physical-trained-coefficient
                            (env (s03-source-edge-environment (mv-nth 0 (s03-trained-work-edge prior fetch-pin))
                                                               wait-pin (s260-source-configuration))))
                 (:instance s03-the-single-read-output-is-the-measured-weight-contact
                            (sample (mv-nth 2 (s03-trained-work-edge prior fetch-pin))))
                 (:instance s03-the-physical-weight-read-word-is-a-saved-contact-in-each-clock
                            (common (s260-source-configuration)) (pins fetch-pin))
                 (:instance s03-the-physical-weight-read-word-is-a-saved-contact-in-each-clock
                            (common (s260-source-configuration)) (pins wait-pin)
                            (prior (mv-nth 0 (s03-trained-work-edge prior fetch-pin))))
                 (:instance s03-the-physical-weight-read-word-is-a-saved-contact-in-each-clock
                            (common (s260-source-configuration)) (pins issue-pin)
                            (prior (mv-nth 0 (s03-trained-work-edge
                                      (mv-nth 0 (s03-trained-work-edge prior fetch-pin)) wait-pin)))))
           :in-theory (union-theories '(s03-trained-work-edge s03-the-trained-gain-word-encoded-for-the-fitted-port-is-ten-bits
                                        cons-equal car-cons cdr-cons (:e nfix) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
