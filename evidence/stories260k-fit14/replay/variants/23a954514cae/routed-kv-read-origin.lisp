(in-package "SV")
(include-book "routed-kv-cold-attention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-read-typing" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

; PC 43 reads K for the score MAC. PC 51 reads V for the attention MAC.
; The cache lane is the grouped head number followed by the within-head lane.
(defthmd s14-fit14-captures-the-original-attention-cache-operand
  (b* ((pc (if v 51 43))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (bank (m5d-rkv-bank ell))
       (next (s14-public-native-high prior 1 rx))
       (tx (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape))
       (operand (cadr (nth 2 (cadr tx)))))
    (implies (and (booleanp v) (bitp rx)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior)
                  (s14-kv-shared-running-controls-known prior rx)
                  (m5d-rkv-reached prior rx cursor)
                  (m5d-rkv-valid-prefix (acl2::m5d-ordinal-at-clock cursor) prior ram))
      (and (equal (car tx) :mac)
           (equal (car (nth 2 (cadr tx)))
                  (list (if v :vc :kc) ell j (m5d-rkv-attention-lane i k)))
           (equal (m5d-rkv-selector v next) bank)
           (equal (svex-env-lookup (m5d-kv-read-pin v bank) (m5d-kv-board-low prior rx)) 1)
           (equal (m5d-rkv-original-read-address v 14 (m5d-kv-board-low prior rx))
                  (m5d-rkv-row ell i j k))
           (equal (m5d-rkv-register-word v bank 16 next) (loghead 16 operand)))))
  :hints (("Goal"
    :use ((:instance s14-public-state-and-kv-depth-bits-type-the-actual-fitted-read (bank (m5d-rkv-bank ell)))
          (:instance m5d-real-kv-selector-captures-the-fetch-depth-and-holds-otherwise
            (pc (if v 51 43)) (age 0) (bank (m5d-rkv-bank ell)))
          (:instance m5d-real-kv-read-enabled-only-for-its-attention-instruction-and-depth
            (pc (if v 51 43)) (age 0) (bank (m5d-rkv-bank ell)))
          (:instance m5d-kv-actual-read-enable-is-the-original-bank-pin (bank (m5d-rkv-bank ell)))
          (:instance m5d-real-kv-read-samples-its-scheduled-model-row
            (pc (if v 51 43)) (age 0) (bank (m5d-rkv-bank ell)))
          m5d-kv-fetched-address-is-the-original-14-bit-read-bus
          (:instance m5d-routed-kv-fetch-captures-its-entire-word-or-frames
            (pc (if v 51 43)) (age 0) (bank (m5d-rkv-bank ell)))
          m5d-rkv-current-layer-contains-the-original-physical-operand
          m5d-rkv-m1-selected-cache-operand)
    :in-theory (union-theories '(m5d-rkv-reached m5d-rkv-bank m5d-rkv-read-active bitp (:e equal))
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
