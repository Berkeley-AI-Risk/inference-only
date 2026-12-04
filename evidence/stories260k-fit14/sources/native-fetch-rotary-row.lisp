(in-package "SV")

(include-book "native-fetch-rotary-response" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "registered-rom-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "observer-address-identities" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-fetch-rotary-images-are-the-canonical-trained-order
   (equal (s14-fixed-rotary-words) (acl2::s14-flat-canonical-rotary))))

(local
 (defthmd s14-fetch-one-s16-image-selects-the-bank-word
   (equal (s14-prom-plane-lookup 16 index (list image))
          (loghead 16 (logtail (* 16 index) image)))
   :hints (("Goal" :in-theory (enable s14-prom-plane-lookup)))))

(local
 (defthmd s14-fetch-original-rotary-cell-is-the-exact-signed-m1-operand
   (let ((index (s14-flat-address address)))
     (implies (acl2::s14-model-index-p address acl2::*s14-rotary-dimensions*)
       (equal (logext 16 (loghead 16 (logtail (* 16 index) (car *s14-native-rotary*))))
              (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape))))
   :hints (("Goal"
     :use ((:instance s14-native-weight-and-rotary-flat-address-is-the-logical-index (addr address))
           (:instance s14-every-immutable-bank-word (ra (s14-flat-address address)))
           (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
                      (acl2::addr address) (acl2::ram ram) (acl2::tape tape))
           (:instance s14-fetch-one-s16-image-selects-the-bank-word
                      (index (s14-flat-address address)) (image (car *s14-native-rotary*)))
           s14-fetch-rotary-images-are-the-canonical-trained-order)
     :in-theory (union-theories '(s14-rotary-value (:e car) (:e cons)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fit14-enabled-rotary-row-carries-the-original-address-and-signed-operand
  (let* ((lane (s14-fetch-rotary-lane))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (index (s14-probe-word (nth 4 lane) pre))
         (env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (svex-env-boolmasks-ok env (s14-fetch-rotary-observation-masks))
                  (acl2::s14-model-index-p address acl2::*s14-rotary-dimensions*)
                  (equal index (s14-flat-address address))
                  (s14-runtime-address-matches :rotary index address))
      (and (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post)
                  (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
    :use ((:instance s14-fit14-enabled-rotary-observer-returns-the-authenticated-sixteen-bits)
          s14-fetch-original-rotary-cell-is-the-exact-signed-m1-operand
          (:instance s14-native-weight-and-rotary-flat-address-is-the-logical-index (addr address))
          (:instance s14-runtime-address-match-is-exact
            (bank :rotary) (number (s14-flat-address address))))
    :in-theory (union-theories '(s14-lane-address s14-lane-word unsigned-byte-p integer-range-p natp
                 (:e s14-fetch-rotary-lane) (:e len) (:e nth) (:e car) (:e equal)
                 (:e nfix) (:type-prescription acl2::loghead-type)
                 acl2::commutativity-of-+ acl2::unicity-of-0 acl2::fix)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
