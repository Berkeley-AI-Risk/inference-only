(in-package "SV")
(include-book "source-pre-head-cache-observer-read-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-matching-read-enables-recover-the-cache-half-enable
  (implies (bitp enable)
    (equal (s260-common-enable (repeat 16 enable)) enable))
  :hints (("Goal" :cases ((equal enable 1))
           :in-theory (union-theories '(bitp (:e s260-common-enable) (:e repeat) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-copies-of-the-read-address-contain-no-other-cache-address
  (equal (remove-equal address (repeat count address)) nil)
  :hints (("Goal" :induct (repeat count address) :in-theory (enable repeat remove-equal)))))

(local (defthmd s03-matching-read-addresses-recover-the-cache-half-address
  (equal (s260-common-value (repeat 16 address)) address)
  :hints (("Goal"
           :in-theory (enable s260-common-value s03-copies-of-the-read-address-contain-no-other-cache-address)
           :do-not-induct t))))

(local (fgl::def-fgl-thm s03-a-cache-read-address-rejoins-its-measured-high-and-low-parts
  (implies (unsigned-byte-p 15 address)
    (and (unsigned-byte-p 14 (loghead 14 address))
         (equal (+ (loghead 14 address) (* 16384 (acl2::logbit 14 address))) address)))
  :rule-classes nil))

(defthmd s03-an-observed-cache-half-read-decodes-the-full-address-and-signed-word
  (b* ((gate (s03-cache-plane-half-enabled enable address half))
       (enables (s260-port-values (s260-bank-plane-ports 16 unit half '("CEB")) pre))
       (addresses (s260-port-values (s260-bank-plane-ports 16 unit half '("ADB")) pre))
       (data (s260-port-values (s260-bank-plane-ports 16 unit half '("DO")) post)))
    (implies (and (bitp enable) (bitp half) (equal enables (repeat 16 gate))
                  (implies (equal gate 1)
                    (and (unsigned-byte-p 15 address) (signed-byte-p 16 word)
                         (equal addresses (repeat 16 (loghead 14 address)))
                         (equal (s260-bit-plane-word data) (loghead 16 word)))))
      (equal (s260-kv-half-row bank unit half nil pre post)
             (if (equal gate 1) (list (list bank (s260-address-from-pins bank address) word)) nil))))
  :hints (("Goal"
           :use ((:instance s03-matching-read-enables-recover-the-cache-half-enable
                            (enable (s03-cache-plane-half-enabled enable address half)))
                 (:instance s03-matching-read-addresses-recover-the-cache-half-address
                            (address (loghead 14 address)))
                 s03-a-cache-read-address-rejoins-its-measured-high-and-low-parts)
           :in-theory (e/d (s260-kv-half-row s260-observed-lane s03-cache-plane-half-enabled
                            acl2::logext-identity bitops::cancel-loghead-under-logext)
                           (s260-bank-plane-ports s260-port-values s260-common-value
                            s260-common-enable s260-bit-plane-word s260-address-from-pins loghead logext))
           :do-not '(preprocess)
           :do-not-induct t)))
