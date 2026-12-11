(in-package "SV")
(include-book "source-pre-head-cache-read-planes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-cache-selector-bit-is-the-address-high-bit
  (implies (unsigned-byte-p 15 address)
    (and (equal (4vec-part-select 14 1 address) (acl2::logbit 14 address))
         (bitp (acl2::logbit 14 address))))
  :rule-classes nil))

(local (defthmd s03-the-cache-selector-samples-the-bank-read-port
  (let ((ports (s03-pre-head-cache-controls bank pre))
        (select (s03-measured-paths (s03-cache-selector-paths bank) pre)))
    (and (equal (car select) (car ports))
         (equal (cadr select) (cadr ports))))
  :hints (("Goal" :cases ((eq bank :kc))
           :in-theory (enable s03-pre-head-cache-controls s03-cache-selector-paths
                              s260-array-port-paths s260-port-values s03-measured-paths)))))

(defthmd s03-the-configured-source-edge-saves-the-half-of-the-clocked-cache-read
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common))
       ((list re ra & &) (s03-pre-head-cache-controls bank pre)))
    (implies (and (equal re 1) (unsigned-byte-p 15 ra))
      (and (equal (s03-cache-selector-saved bank after) (acl2::logbit 14 ra))
           (bitp (s03-cache-selector-saved bank after)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-physical-cache-selector-captures-the-enabled-read-address-half
                            (common (s260-source-configuration)) (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins pin))
                 (:instance s03-the-cache-selector-samples-the-bank-read-port
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-the-cache-selector-bit-is-the-address-high-bit
                            (address (cadr (s03-pre-head-cache-controls bank
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-on-the-clock-after-a-cache-read-the-observed-bit-is-the-old-addressed-data
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common))
       ((mv & next-pre &) (s03-work-edge (s03-source-edge-environment after next-pin common)))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (observed (car (s03-measured-paths (list (s03-cache-read-data-path bank)) next-pre))))
    (implies (and (member-equal bank '(:kc :vc)) (unsigned-byte-p 4 bit)
                  (equal re 1) (unsigned-byte-p 15 ra) (bitp we)
                  (implies (equal we 1) (unsigned-byte-p 15 wa)))
      (equal (4vec-part-select bit 1 observed)
             (s03-cache-flat-saved-bit bank ra bit prior))))
  :hints (("Goal"
           :use (s03-the-configured-source-edge-saves-the-half-of-the-clocked-cache-read
                 (:instance stories260k-fit03-a-cache-clock-frames-other-flat-addresses-and-reads-the-old-addressed-bit
                            (pins pin) (address (cadr (s03-pre-head-cache-controls bank
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))))
                 (:instance stories260k-fit03-the-cache-read-word-observes-only-the-selected-saved-bank-registers
                            (prior (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
                            (pins next-pin) (common (s260-source-configuration)))
                 (:instance s03-each-bit-of-the-saved-cache-read-word-is-its-selected-physical-plane-register
                            (saved (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
                            (half (s03-cache-selector-saved bank
                                     (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration)))))))
           :in-theory (union-theories '(s03-cache-flat-addressed-plane car-cons (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
