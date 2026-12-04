; The token read port is gated off during all running clocks outside FETCH.
(in-package "SV")

(include-book "native-joint-token-fetch-strobe" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-running-storage-case" :dir :fit14-fetch-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-terminal-readiness" :dir :fit14-fetch-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthmd s14-a-store-one-hot-mask-has-no-token-read-bit
   (let ((mask (s14-effect-store-one-hot i)))
     (and (natp mask)
          (equal (logbit (s14-scheduled-scratch-strobe-bit :token nil) mask) 0)))
   :hints (("Goal" :cases ((equal (nfix i) 0) (equal (nfix i) 1)
                          (equal (nfix i) 2) (equal (nfix i) 3))
     :in-theory (enable s14-effect-store-one-hot logbit
                        bitops::logbitp-of-ash-out-of-range
                        (:e ash) (:e logbitp) (:e s14-scheduled-scratch-strobe-bit))))))

(local
 (defthmd s14-the-aligned-terminal-clock-disables-the-token-read-strobe
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                 (bitp rx)
                 (s14-event-cursor-can-complete (m5d-vg-cursor-view prior)))
     (equal (car (s14-scalar-clock-word :token prior 1 rx)) 0))
   :hints (("Goal"
     :use ((:instance s14-aligned-terminal-service-clock-connects-the-real-done-wire-to-source-commit
              (edge 0))
           (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1))
           (:instance s14-measured-terminal-retirement-writes-best-and-holds-the-other-eight-scalars
              (bank :token) (rst 1)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
           s14-native-legal-control-statep s14-aligned-terminal-service-clockp
           (:e assoc-equal) (:e bitp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-no-running-nonfetch-clock-asserts-the-real-token-read
  (let ((age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (bitp rx)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (not (member-equal age '(0 1))))
      (equal (car (s14-scalar-clock-word :token prior 1 rx)) 0)))
  :hints (("Goal"
    :cases ((s14-event-cursor-can-complete (m5d-vg-cursor-view prior))
            (s14-scratch-original-write-clock rom ref))
    :use (s14-the-aligned-terminal-clock-disables-the-token-read-strobe
          (:instance s14-aligned-running-write-clock-has-the-original-instruction-mask
            (pins (list 1 rx)))
          (:instance s14-a-store-one-hot-mask-has-no-token-read-bit
            (i (nth (if (equal (nth 7 (m5d-vg-cursor-view prior)) 4) 2 1)
                    (s14-effect-store-site (nth 2 (m5d-vg-cursor-view prior))))))
          (:instance s14-a-binary-observed-storage-mask-supplies-the-actual-scalar-port-strobes
            (bank :token) (rst 1))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (pins (list 1 rx)))
          (:instance s14-aligned-nonfetch-nonwrite-clock-is-interior-or-offslot (pins (list 1 rx)))
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1))
          (:instance s14-measured-parked-and-quiet-clocks-disable-the-nine-fitted-scalar-ports
            (bank :token) (rst 1))
          (:instance s14-measured-other-engine-age-disables-the-nine-scalar-ports
            (bank :token) (pc (nth 2 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-native-legal-control-statep (:e assoc-equal) (:e bitp) (:e equal)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

