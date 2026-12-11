(in-package "SV")
(include-book "source-pre-head-cache-physical-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-cache-indexed-plane (bank half bit)
  (s260-plane-path (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank") half bit))

(defund s03-cache-flat-addressed-plane (bank address bit)
  (s03-cache-indexed-plane bank (acl2::logbit 14 address) bit))

(defund s03-cache-flat-saved-bit (bank address bit prior)
  (4vec-part-select (loghead 14 address) 1
                   (car (s03-cache-plane-saved-words (s03-cache-flat-addressed-plane bank address bit) prior))))

(local (defthmd s03-the-indexed-plane-is-in-its-cache-half
  (implies (and (natp n) (natp bit) (< bit n))
    (member-equal (s260-plane-path unit half bit) (s260-list-planes n unit half)))
  :hints (("Goal" :induct (s260-list-planes n unit half)
           :in-theory (e/d (s260-list-planes) (s260-plane-path))))))

(defthmd s03-a-binary-half-and-defined-bit-name-a-released-cache-plane
  (implies (and (member-equal bank '(:kc :vc)) (bitp half) (unsigned-byte-p 4 bit))
    (member-equal (s03-cache-indexed-plane bank half bit) (s260-cache-planes)))
  :hints (("Goal"
           :cases ((eq bank :kc) (equal half 0))
           :use ((:instance s03-the-indexed-plane-is-in-its-cache-half
                            (n 16) (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))))
           :in-theory (e/d (s03-cache-indexed-plane s260-cache-planes bitp unsigned-byte-p integer-range-p natp)
                           (s260-list-planes s260-plane-path)))))

(local (fgl::def-fgl-thm s03-a-physical-half-and-the-local-address-identify-the-full-cache-address
  (implies (and (unsigned-byte-p 15 address) (unsigned-byte-p 15 other))
    (and (bitp (acl2::logbit 14 address))
         (unsigned-byte-p 14 (loghead 14 address))
         (equal (and (equal (acl2::logbit 14 address) (acl2::logbit 14 other))
                     (equal (loghead 14 address) (loghead 14 other)))
                (equal address other))))
  :rule-classes nil))

(local (defthmd s03-the-plane-of-a-flat-address-denotes-its-observed-cache-bank-half-and-bit
  (let ((prefix (s03-cache-flat-addressed-plane bank address bit)))
    (implies (member-equal bank '(:kc :vc))
      (and (equal (if (s03-cache-plane-is-key-p prefix) :kc :vc) bank)
           (equal (nth 2 prefix) (acl2::logbit 14 address))
           (equal (nth 4 prefix) bit))))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (enable s03-cache-flat-addressed-plane s03-cache-indexed-plane
                              s03-cache-plane-is-key-p s260-plane-path member-equal nth)
           :do-not-induct t))))

(defthm stories260k-fit03-a-cache-clock-frames-other-flat-addresses-and-reads-the-old-addressed-bit
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv after & &) (s03-configured-source-edge prior pins common))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (prefix (s03-cache-flat-addressed-plane bank address bit))
       (old-bit (s03-cache-flat-saved-bit bank address bit prior))
       (new-bit (s03-cache-flat-saved-bit bank address bit after))
       (latched (4vec-part-select 0 1 (cadr (s03-cache-plane-saved-words prefix after)))))
    (implies (and (member-equal bank '(:kc :vc)) (unsigned-byte-p 15 address)
                  (unsigned-byte-p 4 bit) (bitp we) (bitp re)
                  (implies (equal we 1) (unsigned-byte-p 15 wa))
                  (implies (equal re 1) (unsigned-byte-p 15 ra)))
      (and (equal new-bit (if (and (equal we 1) (equal wa address))
                              (4vec-part-select bit 1 (s03-head-contact "result" pre))
                            old-bit))
           (implies (and (equal re 1) (equal ra address)) (equal latched old-bit)))))
  :hints (("Goal"
           :use (s03-the-plane-of-a-flat-address-denotes-its-observed-cache-bank-half-and-bit
                 (:instance s03-a-binary-half-and-defined-bit-name-a-released-cache-plane
                            (half (acl2::logbit 14 address)))
                 (:instance s03-a-physical-half-and-the-local-address-identify-the-full-cache-address
                            (other address))
                 (:instance s03-a-physical-half-and-the-local-address-identify-the-full-cache-address
                            (other (cadddr (s03-pre-head-cache-controls bank
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))))
                 (:instance stories260k-fit03-a-configured-cache-clock-reads-old-data-and-only-writes-the-addressed-plane-bit
                            (prefix (s03-cache-flat-addressed-plane bank address bit)) (idx (loghead 14 address))))
           :in-theory (union-theories '(s03-cache-flat-saved-bit s03-cache-flat-addressed-plane
                                        s03-cache-plane-half-enabled (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
