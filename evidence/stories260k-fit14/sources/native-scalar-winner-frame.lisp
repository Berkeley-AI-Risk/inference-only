; The physical winner clock shares the low nine bits of the fitted result bus.
(in-package "SV")

(include-book "native-winner-known" :dir :fit14-v2 :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reset-winner" :dir :fit14-v2 :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-control-join" :dir :fit14-v2 :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-write-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svex/rsh-concat" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-winner-frame-join-one-lane-to-a-concatenated-result
   (implies (natp n)
     (equal (4vec-concat 1 lo (4vec-concat n word high))
            (4vec-concat (1+ n) (4vec-concat 1 lo word) high)))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative
               (w1 (1+ n)) (w2 1) (a lo) (b word) (c high)))
     :in-theory (e/d (2vec-p 2vec->val 2vec 4vec 4vec->upper 4vec->lower
                      4vec-concat-of-0)
                     (4vec-concat))
     :do-not-induct t))))

(local
 (defthm s14-winner-frame-sampled-bus-is-a-four-vector
   (4vec-p (s14-winner-sampled-bus names pre))
   :hints (("Goal" :in-theory (e/d (s14-winner-sampled-bus) (4vec-concat))))))

(local
 (defthmd s14-winner-frame-join-contact-lists
   (equal (s14-winner-sampled-bus (append lo hi) pre)
          (4vec-concat (len lo) (s14-winner-sampled-bus lo pre)
                       (s14-winner-sampled-bus hi pre)))
   :hints (("Goal" :induct (len lo)
     :in-theory (e/d (s14-winner-sampled-bus
          s14-winner-frame-join-one-lane-to-a-concatenated-result 4vec-concat-of-0)
        (4vec-concat svex-env-lookup))))))

(local
 (defthm s14-winner-frame-contact-list-has-requested-width
   (equal (len (s14-scratch-address-names "result" n)) (nfix n))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names) (m5d-kv-contact-bit))))))

(local
 (defthmd s14-winner-frame-sampled-contacts-are-the-fitted-result-projection
   (equal (s14-winner-sampled-bus (s14-scratch-address-names "result" n) pre)
          (s14-native-store-result-projection n pre))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names s14-native-store-result-projection
           s14-winner-sampled-bus s14-winner-frame-join-contact-lists)
       (4vec-concat m5d-kv-contact-bit svex-env-lookup))))))

(defthmd s14-winner-d-port-is-the-low-nine-bits-of-the-fitted-writeback
  (equal (s14-winner-sampled-bus *s14-winner-data-contact-names* pre)
         (4vec-concat 9 (s14-native-store-result-projection 64 pre) 0))
  :hints (("Goal"
    :use ((:instance s14-winner-frame-sampled-contacts-are-the-fitted-result-projection (n 9))
          (:instance s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
                     (w 9) (n 64) (snapshot pre)))
    :in-theory (union-theories '((:e s14-scratch-address-names) (:e natp) (:e <) (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-winner-frame-zero-extended-result-is-the-original-low-nine
   (equal (4vec-concat 9 (loghead 64 result) 0) (loghead 9 result))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec
                                   bitops::loghead-of-loghead-2)))))

(local
 (defthmd s14-winner-frame-known-integer-has-no-unknown-bits
   (implies (integerp word) (4vec-boolmaskp word 511))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec->upper 4vec->lower)))))

(defthmd s14-fitted-winner-clock-carries-the-old-mask-or-the-selected-original-result
  (b* ((pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
       (ce (svex-env-lookup *s14-winner-clock-enable-name* pre))
       (next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx) (bitp ce)
                  (if (equal ce 1)
                      (equal (s14-native-store-result-projection 64 pre) (loghead 64 result))
                    (s14-native-winner-bits-known prior)))
      (and (s14-native-winner-bits-known next)
           (implies (equal ce 1)
             (equal (svex-env-lookup (s14-public-register-key "winner") next)
                    (loghead 9 result))))))
  :hints (("Goal"
    :cases ((equal (svex-env-lookup *s14-winner-clock-enable-name*
                             (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))) 1))
    :use (s14-winner-rising-edge-captures-nine-actual-result-pins-or-retains-the-prior
          s14-real-winner-disabled-ce-preserves-the-control-mask-without-any-public-state-premise
          (:instance s14-winner-d-port-is-the-low-nine-bits-of-the-fitted-writeback
                     (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))))
    :in-theory (union-theories '(s14-native-winner-bits-known
                  s14-winner-frame-zero-extended-result-is-the-original-low-nine
                  (:type-prescription acl2::loghead-type)
                  s14-winner-frame-known-integer-has-no-unknown-bits
                  (:e bitp) bitp (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-physical-reset-retains-a-known-winner-mask
  (implies (and (bitp rx) (s14-native-winner-bits-known prior))
    (s14-native-winner-bits-known (s14-public-native-high prior 0 rx)))
  :hints (("Goal"
    :use (s14-qualified-reset-retains-the-nine-physical-winner-bits
          (:instance s14-mask-511-makes-the-retained-winner-an-unsigned-nine-bit-number
                     (word (svex-env-lookup (s14-public-register-key "winner") prior))))
    :in-theory (union-theories '(s14-native-winner-bits-known s14-reset-state-actual s14-public-native-high
                  s14-winner-frame-known-integer-has-no-unknown-bits
                  unsigned-byte-p integer-range-p (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
