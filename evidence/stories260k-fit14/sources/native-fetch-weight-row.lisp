(in-package "SV")

(include-book "native-fetch-weight-response" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "registered-rom-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "observer-address-identities" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-fetch-weight-images-are-the-canonical-trained-order
   (equal (s14-fixed-weight-words) (acl2::s14-flat-canonical-weights))))

(local
 (defthmd s14-fetch-original-weight-cell-is-the-exact-signed-m1-operand
   (let ((flat (s14-flat-address address)))
     (implies (acl2::s14-model-index-p address acl2::*s14-learned-dimensions*)
       (equal (logext 10 (s14-prom-plane-lookup 1 (loghead 14 flat)
                                              (nth (logtail 14 flat) *s14-native-w10*)))
              (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape))))
   :hints (("Goal"
     :use ((:instance s14-native-weight-and-rotary-flat-address-is-the-logical-index (addr address))
           (:instance s14-every-immutable-bank-word (wa (s14-flat-address address)))
           (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
                      (acl2::addr address) (acl2::ram ram) (acl2::tape tape))
           s14-fetch-weight-images-are-the-canonical-trained-order)
     :in-theory (union-theories '(s14-weight-value unsigned-byte-p integer-range-p natp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-weight-layout-includes-every-listed-bank
   (implies (and (natp bank) (natp n) (< bank n) (s14-fetch-weight-lanes-have-the-original-layout n))
     (let ((lane (s14-fetch-weight-lane bank)))
       (and (eq (car lane) :weights) (equal (nth 1 lane) (ash bank 14))
            (equal (len (nth 6 lane)) 10) (equal (nth 8 lane) 1))))
   :hints (("Goal" :induct (s14-fetch-weight-lanes-have-the-original-layout n)
     :in-theory (e/d (s14-fetch-weight-lanes-have-the-original-layout)
                     (s14-fetch-weight-lane ash nth len))))))

(local
 (defthmd s14-fetch-weight-catalog-uses-the-original-base-and-signed-width
   (implies (and (natp bank) (< bank 16))
     (let ((lane (s14-fetch-weight-lane bank)))
       (and (eq (car lane) :weights) (equal (nth 1 lane) (ash bank 14))
            (equal (len (nth 6 lane)) 10) (equal (nth 8 lane) 1))))
   :hints (("Goal" :use ((:instance s14-fetch-weight-layout-includes-every-listed-bank (n 16)))
     :in-theory (union-theories '((:e s14-fetch-weight-lanes-have-the-original-layout) (:e natp))
                  (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-weight-bank-offset-is-natural
   (natp (loghead 14 flat))))

(local
 (defthmd s14-fetch-weight-bank-base-is-natural
   (implies (natp bank) (natp (ash bank 14)))))

(defthmd s14-fit14-enabled-weight-row-carries-the-original-address-and-signed-operand
  (let* ((lane (s14-fetch-weight-lane bank))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (index (s14-probe-word (nth 4 lane) pre))
         (flat (s14-flat-address address))
         (env (s14-public-native-base 1 rx prior)))
    (implies (and (natp bank) (< bank 16) (bitp rx)
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank))
                  (acl2::s14-model-index-p address acl2::*s14-learned-dimensions*)
                  (equal bank (logtail 14 flat))
                  (equal index (loghead 14 flat))
                  (s14-runtime-address-matches :weights (+ (ash bank 14) index) address))
      (and (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post)
                  (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
    :use ((:instance s14-fetch-weight-bank-offset-is-natural (flat (s14-flat-address address)))
          s14-fit14-enabled-weight-observer-returns-the-authenticated-ten-bits
          (:instance s14-fetch-native-plane-lookup-is-natural
             (w 1) (index (loghead 14 (s14-flat-address address)))
             (images (nth bank *s14-native-w10*)))
          s14-fetch-original-weight-cell-is-the-exact-signed-m1-operand
          s14-fetch-weight-bank-base-is-natural
          s14-fetch-weight-catalog-uses-the-original-base-and-signed-width
          (:instance s14-runtime-address-match-is-exact
             (bank :weights)
             (number (+ (ash bank 14) (loghead 14 (s14-flat-address address))))))
    :in-theory (union-theories '(s14-lane-address s14-lane-word nfix natp
                 (:e equal) (:e natp) (:type-prescription acl2::loghead-type)
                 (:type-prescription bitops::ash-natp-type)
                 acl2::commutativity-of-+)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
