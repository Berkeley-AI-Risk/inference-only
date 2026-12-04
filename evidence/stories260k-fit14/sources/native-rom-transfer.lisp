(in-package "SV")
(include-book "immutable-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "immutable-return" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "exp-binding" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "trained-flat-index" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(assert-event (equal *s14-table-geometry* acl2::*s14-learned-dimensions*))
(local (defthmd s14-shared-native-trained-images
 (and (equal (s14-fixed-weight-words) (acl2::s14-flat-canonical-weights))
      (equal (s14-fixed-rotary-words) (acl2::s14-flat-canonical-rotary))
      (equal (exp-words) (acl2::s14-flat-canonical-exp)))))
(local (in-theory (disable (s14-fixed-weight-words) (s14-fixed-rotary-words) (exp-words)
   s14-fixed-weight-words s14-fixed-rotary-words exp-words
   (acl2::s14-flat-canonical-weights) (acl2::s14-flat-canonical-rotary) (acl2::s14-flat-canonical-exp)
   acl2::s14-flat-canonical-weights acl2::s14-flat-canonical-rotary acl2::s14-flat-canonical-exp
   (acl2::stories260k-fixed-rom) acl2::stories260k-fixed-rom)))
(defthmd s14-native-weight-and-rotary-flat-address-is-the-logical-index
 (let ((a (s14-flat-address addr)))
  (and (implies (acl2::s14-model-index-p addr acl2::*s14-learned-dimensions*)
        (and (equal a (acl2::s14-model-linear-index addr acl2::*s14-learned-dimensions*))
             (unsigned-byte-p 18 a) (< a 260032)))
       (implies (acl2::s14-model-index-p addr acl2::*s14-rotary-dimensions*)
        (and (equal a (acl2::s14-model-linear-index addr acl2::*s14-rotary-dimensions*))
             (unsigned-byte-p 10 a)))))
 :hints (("Goal" :cases ((equal (nth 1 addr) :emb) (equal (nth 1 addr) :an) (equal (nth 1 addr) :wq)
      (equal (nth 1 addr) :wk) (equal (nth 1 addr) :wv) (equal (nth 1 addr) :wo) (equal (nth 1 addr) :fn)
      (equal (nth 1 addr) :w1) (equal (nth 1 addr) :w2) (equal (nth 1 addr) :w3) (equal (nth 1 addr) :final)
      (equal (nth 1 addr) :cos) (equal (nth 1 addr) :sin))
     :in-theory (e/d (acl2::s14-model-index-p acl2::s14-model-linear-index acl2::s14-model-role-base
                   s14-flat-address s14-rom-offset acl2::tp-product unsigned-byte-p integer-range-p assoc-equal)
                (nth)) :do-not-induct t)))
(defthm s14-native-qualified-trained-weight-and-rotary-return-the-actual-m1-tensor-read
 (let* ((address (s14-flat-address addr))
        (math (acl2::tp-read addr ram (acl2::stories260k-fixed-rom) tape))
        (pins (s14-immutable-native-pins pc age busy fault reset permit address saved payload)))
  (and (implies (and (acl2::s14-model-index-p addr acl2::*s14-learned-dimensions*)
             (unsigned-byte-p 8 pc) (< pc 104) (unsigned-byte-p 7 age) (bitp busy) (bitp fault) (bitp reset) (bitp permit)
             (unsigned-byte-p 4 saved) (unsigned-byte-p 160 payload) (s14-w10-request-p pc age busy fault reset permit))
     (equal (s14-native-w10-return address (nth 0 pins) (nth 3 pins) saved payload) math))
       (implies (and (acl2::s14-model-index-p addr acl2::*s14-rotary-dimensions*) (unsigned-byte-p 16 old))
          (equal (logext 16 (s14-prom-plane-edge 16 address *s14-native-rotary* 1 old)) math))))
 :hints (("Goal" :use (s14-native-weight-and-rotary-flat-address-is-the-logical-index s14-shared-native-trained-images
     (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads (acl2::addr addr) (acl2::ram ram) (acl2::tape tape))
     (:instance s14-native-schedule-to-visible-trained-weight (address (s14-flat-address addr)))
     (:instance s14-fitted-rotary-native-word-or-hold (req 1) (addr (s14-flat-address addr))))
     :in-theory (e/d (bitp) ((:e bitp) s14-flat-address acl2::s14-model-index-p acl2::s14-model-linear-index
        s14-w10-request-p s14-native-w10-return s14-immutable-native-pins s14-prom-plane-edge acl2::tp-read nth
        unsigned-byte-p logext)) :do-not-induct t)) :rule-classes nil)
(defthm s14-native-exponential-issue-at-the-clamped-m1-tensor-address
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 31 low) (bitp old-end) (bitp permit))
  (let* ((i (s14-exp-index-of a)) (addr (list :rom :exp 0 0 i)))
    (equal (nth 2 (s14-native-exp-two-edges a low old-end permit))
           (acl2::tp-read addr ram (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :use (s14-exp-index-bounds s14-native-exp-issue-carries-selected-m2-word s14-shared-native-trained-images
        (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
                   (acl2::addr (list :rom :exp 0 0 (s14-exp-index-of a))) (acl2::ram ram) (acl2::tape tape)))
    :in-theory (e/d (acl2::s14-model-index-p acl2::s14-model-linear-index acl2::s14-model-role-base)
       (s14-exp-index-of s14-native-exp-two-edges acl2::tp-read unsigned-byte-p)) :do-not-induct t))
 :rule-classes nil)
