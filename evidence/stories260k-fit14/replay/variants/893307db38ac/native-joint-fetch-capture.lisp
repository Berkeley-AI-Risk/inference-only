; A measured ordinary FETCH can supply the original ISSUE latch argument.
(in-package "SV")

(include-book "native-intake-fetch-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(defthmd s14-ordinary-intake-comes-from-the-actual-selected-fetch-successor
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (fetch-prior (if (equal phase 0) prior middle))
       (fetch-rx (if (equal phase 0) rx0 rx1))
       (captured (s14-intake-read-response bank (s14-public-native-high fetch-prior 1 fetch-rx)))
       (width (s14-ordinary-source-width bank)))
    (implies (and (s14-intake-response-bank-p bank)
                  (bitp phase) (bitp rx0) (bitp rx1) (posp width)
                  (equal (s14-intake-read-enable bank fetch-prior fetch-rx) 1)
                  (implies (equal phase 0) (equal (s14-intake-read-enable bank middle rx1) 0))
                  (unsigned-byte-p width captured)
                  (equal (logext width captured) value))
      (s14-intake-ordinary-argument-p bank phase prior rx0 rx1 value)))
  :hints (("Goal"
    :cases ((equal phase 0))
    :use ((:instance s14-intake-fitted-response-captures-or-holds
             (prior (if (equal phase 0) prior (s14-public-native-high prior 1 rx0)))
             (rx (if (equal phase 0) rx0 rx1)))
          (:instance bitops::signed-byte-p-of-logext
             (bitops::size (s14-ordinary-source-width bank))
             (bitops::size1 (s14-ordinary-source-width bank))
             (bitops::i (s14-intake-read-response bank
                 (s14-public-native-high (if (equal phase 0) prior (s14-public-native-high prior 1 rx0))
                   1 (if (equal phase 0) rx0 rx1)))))
          (:instance acl2::loghead-identity
             (acl2::size (s14-ordinary-source-width bank))
             (acl2::i (s14-intake-read-response bank
                 (s14-public-native-high (if (equal phase 0) prior (s14-public-native-high prior 1 rx0))
                   1 (if (equal phase 0) rx0 rx1))))))
    :in-theory (union-theories '(s14-intake-ordinary-argument-p s14-intake-response-capture-p
          bitops::cancel-logext-under-loghead posp natp bitp (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
