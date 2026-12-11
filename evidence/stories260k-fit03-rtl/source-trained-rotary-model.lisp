(in-package "SV")
(include-book "source-trained-weight-port" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rom/native-rom" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defund s03-the-reference-word-at-a-rotary-address (address)
  (acl2::tp-read (s260-address-from-pins :rotary address) nil (acl2::stories260k-fixed-rom) nil)))

(local (defun s03-rotary-reference-image-agrees-p (size)
  (if (zp size) t
    (let ((address (1- size)))
      (and (equal (nth address (s260-trained-rom-words :rotary))
                  (s03-the-reference-word-at-a-rotary-address address))
           (s03-rotary-reference-image-agrees-p address))))))

(local (defthmd s03-the-checked-rotary-image-agrees-at-each-address-within-the-bound
  (implies (and (natp address) (natp size) (< address size) (s03-rotary-reference-image-agrees-p size))
    (equal (nth address (s260-trained-rom-words :rotary))
           (s03-the-reference-word-at-a-rotary-address address)))
  :hints (("Goal"
           :induct (s03-rotary-reference-image-agrees-p size)
           :in-theory (e/d (s03-rotary-reference-image-agrees-p) (nth s03-the-reference-word-at-a-rotary-address))))))

(local (defthmd s03-the-trained-rotary-image-agrees-with-all-1024-reference-words
  (s03-rotary-reference-image-agrees-p 1024)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-rotary-reference-image-agrees-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-rotary-reference-word-depends-only-on-the-fixed-rom-address
  (implies (natp address)
    (equal (acl2::tp-read (s260-address-from-pins :rotary address) nil rom nil)
           (acl2::tp-read (s260-address-from-pins :rotary address) ram rom tape)))
  :hints (("Goal"
           :in-theory (e/d (acl2::tp-read s260-address-from-pins) (floor mod acl2::tp-get))
           :do-not-induct t))))

(defthm stories260k-fit03-the-configured-rotary-image-selects-the-exact-signed-reference-word
  (let ((word (acl2::tp-read (s260-address-from-pins :rotary address) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (natp address) (< address 1024))
      (and (signed-byte-p 16 word)
           (equal (loghead 16 (logtail (* 16 address) (s260-rom-bit-image :rotary))) (loghead 16 word)))))
  :hints (("Goal"
           :use (s03-the-trained-rotary-image-agrees-with-all-1024-reference-words
                 (:instance s03-the-checked-rotary-image-agrees-at-each-address-within-the-bound (size 1024))
                 (:instance s03-the-rotary-reference-word-depends-only-on-the-fixed-rom-address
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s260-rotary-and-exponential-logical-addresses (i address)))
           :in-theory (union-theories '(s03-the-reference-word-at-a-rotary-address (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
