(in-package "SV")
(include-book "source-pre-head-cache-read-after-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-clocked-cache-selector-reads-the-same-enable-as-its-bank
  (equal (car (s03-measured-paths (s03-cache-selector-paths bank) pre))
         (car (s03-pre-head-cache-controls bank pre)))
  :hints (("Goal" :cases ((eq bank :kc))
           :in-theory (enable s03-pre-head-cache-controls s03-cache-selector-paths
                              s260-array-port-paths s260-port-values s03-measured-paths)))))

(local (defthmd s03-a-defined-cache-selector-is-already-one-bit-wide
  (implies (bitp half) (equal (4vec-concat 1 half 0) half))
  :hints (("Goal" :in-theory (enable bitp)))))

(local (defthmd s03-an-inhibited-cache-read-keeps-the-defined-bank-selector
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common))
       (half (s03-cache-selector-saved bank prior)))
    (implies (and (bitp half) (equal (car (s03-pre-head-cache-controls bank pre)) 0))
      (equal (s03-cache-selector-saved bank after) half)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-physical-cache-selector-captures-the-enabled-read-address-half
                            (common (s260-source-configuration)) (pins pin))
                 (:instance s03-the-clocked-cache-selector-reads-the-same-enable-as-its-bank
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins pin))
                 (:instance s03-a-defined-cache-selector-is-already-one-bit-wide
                            (half (s03-cache-selector-saved bank prior))))
           :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-named-cache-plane-belongs-to-its-bank
  (implies (member-equal bank '(:kc :vc))
    (equal (if (s03-cache-plane-is-key-p (s03-cache-indexed-plane bank half bit)) :kc :vc)
           bank))
  :hints (("Goal"
           :in-theory (enable s03-cache-plane-is-key-p s03-cache-indexed-plane s260-plane-path)))))

(defthm stories260k-fit03-a-cache-clock-with-both-ports-disabled-holds-each-bit-of-the-output
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common))
       ((mv & next &) (s03-work-edge (s03-source-edge-environment after next-pin common)))
       ((list re & we &) (s03-pre-head-cache-controls bank pre))
       (half (s03-cache-selector-saved bank prior))
       (output-path (list (s03-cache-read-data-path bank))))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half) (unsigned-byte-p 4 bit)
                  (equal re 0) (equal we 0))
      (and (equal (s03-cache-selector-saved bank after) half)
           (equal (4vec-part-select bit 1 (car (s03-measured-paths output-path next)))
                  (4vec-part-select bit 1 (car (s03-measured-paths output-path pre)))))))
  :hints (("Goal"
           :use (s03-an-inhibited-cache-read-keeps-the-defined-bank-selector
                 (:instance s03-a-named-cache-plane-belongs-to-its-bank (half (s03-cache-selector-saved bank prior)))
                 (:instance s03-a-binary-half-and-defined-bit-name-a-released-cache-plane
                            (half (s03-cache-selector-saved bank prior)))
                 (:instance stories260k-fit03-a-configured-cache-clock-reads-old-data-and-only-writes-the-addressed-plane-bit
                            (pins pin) (idx 0) (prefix (s03-cache-indexed-plane bank (s03-cache-selector-saved bank prior) bit)))
                 (:instance stories260k-fit03-the-cache-read-word-observes-only-the-selected-saved-bank-registers
                            (pins pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-cache-read-word-observes-only-the-selected-saved-bank-registers
                            (prior (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
                            (pins next-pin) (common (s260-source-configuration)))
                 (:instance s03-each-bit-of-the-saved-cache-read-word-is-its-selected-physical-plane-register
                            (saved prior) (half (s03-cache-selector-saved bank prior)))
                 (:instance s03-each-bit-of-the-saved-cache-read-word-is-its-selected-physical-plane-register
                            (saved (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
                            (half (s03-cache-selector-saved bank prior))))
           :in-theory (union-theories '(s03-cache-plane-half-enabled car-cons
                                        (:e bitp) (:e equal) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
