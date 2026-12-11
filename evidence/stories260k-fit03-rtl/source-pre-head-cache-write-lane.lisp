(in-package "SV")
(include-book "source-pre-head-cache-address-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-observed-cache-write-bits (width word)
  (if (zp width) nil
    (cons (logcar word) (s03-observed-cache-write-bits (1- width) (logcdr word)))))

(local (defthmd s03-a-single-physical-cache-bit-is-its-own-unsigned-observation
  (implies (bitp bit)
    (equal (s260-pin-word bit 1 nil) bit))
  :hints (("Goal"
           :cases ((equal bit 0))
           :in-theory (union-theories '(bitp (:e s260-pin-word) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-positive-width-cache-word-is-the-low-bit-plus-twice-its-remaining-low-word
  (implies (not (zp width))
    (equal (+ (logcar word) (* 2 (loghead (1- width) (logcdr word))))
           (loghead width word)))
  :hints (("Goal"
           :use ((:instance bitops::loghead** (bitops::size width) (bitops::i word)))
           :in-theory (enable logcons)
           :do-not-induct t))))

(local (defthmd s03-a-sequence-of-defined-cache-plane-bits-reassembles-the-same-low-word
  (equal (s260-bit-plane-word (s03-observed-cache-write-bits width word)) (loghead width word))
  :hints (("Goal"
           :induct (s03-observed-cache-write-bits width word)
           :in-theory (e/d (s03-observed-cache-write-bits s260-bit-plane-word
                            s03-a-single-physical-cache-bit-is-its-own-unsigned-observation
                            s03-a-positive-width-cache-word-is-the-low-bit-plus-twice-its-remaining-low-word)
                           (s260-pin-word logcar logcdr loghead))))))

(local (defthmd s03-sixteen-equal-read-or-write-enables-are-a-single-cache-half-enable
  (implies (bitp enable)
    (equal (s260-common-enable (repeat 16 enable)) enable))
  :hints (("Goal"
           :cases ((equal enable 1))
           :in-theory (union-theories '(bitp (:e s260-common-enable) (:e repeat) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-discarding-the-repeated-cache-address-leaves-no-entries
  (equal (remove-equal address (repeat count address)) nil)
  :hints (("Goal" :induct (repeat count address)
           :in-theory (enable repeat remove-equal)))))

(local (defthmd s03-sixteen-equal-cache-addresses-produce-their-shared-address
  (equal (s260-common-value (repeat 16 address)) address)
  :hints (("Goal"
           :in-theory (enable s260-common-value s03-discarding-the-repeated-cache-address-leaves-no-entries)
           :do-not-induct t))))

(local (fgl::def-fgl-thm s03-rejoining-the-physical-address-bit-and-low-word-gives-the-full-cache-address
  (implies (unsigned-byte-p 15 address)
    (and (unsigned-byte-p 14 (loghead 14 address))
         (equal (+ (loghead 14 address) (* 16384 (acl2::logbit 14 address))) address)))
  :rule-classes nil))

(defthmd s03-an-observed-cache-half-write-decodes-the-full-address-and-signed-word
  (b* ((gate (s03-cache-plane-half-enabled enable address half))
       (enables (s260-port-values (s260-bank-plane-ports 16 unit half '("CEA")) pre))
       (addresses (s260-port-values (s260-bank-plane-ports 16 unit half '("ADA")) pre))
       (plane-words (s260-port-values (s260-bank-plane-ports 16 unit half '("DI")) pre)))
    (implies (and (bitp enable) (bitp half)
                  (equal enables (repeat 16 gate))
                  (implies (equal gate 1)
                    (and (unsigned-byte-p 15 address) (signed-byte-p 16 word)
                         (equal addresses (repeat 16 (loghead 14 address)))
                         (equal plane-words (s03-observed-cache-write-bits 16 word)))))
      (equal (s260-kv-half-row bank unit half t pre post)
             (if (equal gate 1)
                 (list (list bank (s260-address-from-pins bank address) word))
               nil))))
  :hints (("Goal"
           :use ((:instance s03-a-sequence-of-defined-cache-plane-bits-reassembles-the-same-low-word (width 16))
                 (:instance s03-sixteen-equal-read-or-write-enables-are-a-single-cache-half-enable
                            (enable (s03-cache-plane-half-enabled enable address half)))
                 (:instance s03-sixteen-equal-cache-addresses-produce-their-shared-address
                            (address (loghead 14 address)))
                 s03-rejoining-the-physical-address-bit-and-low-word-gives-the-full-cache-address)
           :in-theory (e/d (s260-kv-half-row s260-observed-lane s03-cache-plane-half-enabled
                            acl2::logext-identity bitops::cancel-loghead-under-logext)
                           (s260-bank-plane-ports s260-port-values s260-common-value
                            s260-common-enable s260-bit-plane-word s260-address-from-pins loghead logext))
           :do-not '(preprocess)
           :do-not-induct t)))
