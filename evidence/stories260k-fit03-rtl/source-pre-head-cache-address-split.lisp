(in-package "SV")
(include-book "source-pre-head-cache-plane-wiring"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-cache-plane-half-enabled (enable address half)
  (if (and (equal enable 1) (equal (acl2::logbit 14 address) half)) 1 0))

(local (fgl::def-fgl-thm s03-an-enabled-cache-port-uses-the-upper-address-bit-and-low-address-word
  (implies (and (bitp half) (unsigned-byte-p 15 address))
    (and (equal (4vec-bitand 1 (4vec-== (4vec-part-select 14 1 address) half))
                (s03-cache-plane-half-enabled 1 address half))
         (equal (4vec-part-select 14 1 address) (acl2::logbit 14 address))
         (equal (4vec-concat 14 address 0) (loghead 14 address))
         (unsigned-byte-p 14 (4vec-concat 14 address 0))))
  :rule-classes nil))

(local (defthmd s03-a-disabled-cache-port-is-zero-even-for-an-unknown-address
  (equal (4vec-bitand 0 condition) 0)
  :hints (("Goal"
           :in-theory (enable 4vec-bitand 3vec-bitand 3vec-fix 4vec->upper 4vec->lower
                              4vec 2vec-p 2vec->val)))))

(defthmd s03-the-split-cache-enable-is-defined-whenever-its-logical-address-is-defined
  (implies (and (bitp enable) (bitp half) (implies (equal enable 1) (unsigned-byte-p 15 address)))
    (and (equal (4vec-bitand (4vec-concat 1 enable 0)
                            (4vec-== (4vec-part-select 14 1 address) half))
                (s03-cache-plane-half-enabled enable address half))
         (bitp (s03-cache-plane-half-enabled enable address half))
         (implies (equal enable 1)
           (and (equal (4vec-part-select 14 1 address) (acl2::logbit 14 address))
                (equal (4vec-concat 14 address 0) (loghead 14 address))
                (unsigned-byte-p 14 (4vec-concat 14 address 0))))))
  :hints (("Goal"
           :cases ((equal enable 1))
           :use (s03-an-enabled-cache-port-uses-the-upper-address-bit-and-low-address-word)
           :in-theory (union-theories '(s03-cache-plane-half-enabled
                                        s03-a-disabled-cache-port-is-zero-even-for-an-unknown-address
                                        bitp (:e bitp) (:e 4vec-concat) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
