(in-package "SV")
(include-book "routed-kv-cold-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "kv-match-mac" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defun m5d-rkv-attention-lane (i k) (+ (* 8 (floor i 2)) k))
(local (fgl::def-fgl-thm m5d-rkv-attention-address-and-prior-store-ordinal
 (implies (and (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos) (unsigned-byte-p 3 i)
    (unsigned-byte-p 7 j) (<= j pos) (unsigned-byte-p 3 k))
   (let ((lane (m5d-rkv-attention-lane i k)))
     (and (m5d-rkv-index-p ell j lane)
          (equal (m5d-rkv-row ell i j k) (m5d-kv-row ell j lane))
          (< (m5d-rkv-store-ordinal v ell j lane) (+ (* 320 pos) (* 64 ell) 64))))) :rule-classes nil))
(local (defthmd m5d-rkv-cursor-supplies-the-numeric-types
 (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
  (and (natp i) (natp j) (natp k)
       (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos)))
 :hints (("Goal" :in-theory (union-theories '(s14-progress-domain natp unsigned-byte-p integer-range-p
    car-cons cdr-cons (:e expt) (:e <) (:e equal) (:e eql))
   (theory 'minimal-theory)) :do-not-induct t))))

(defthmd m5d-rkv-active-mac-bounds
 (implies (and (s14-progress-domain (list 1 0 pc age i j k ell pos limit)) (or (equal pc 43) (equal pc 51)))
  (and (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos) (unsigned-byte-p 3 i)
       (unsigned-byte-p 7 j) (<= j pos) (unsigned-byte-p 3 k)))
 :hints (("Goal" :use (m5d-rkv-cursor-supplies-the-numeric-types m5d-running-hardware-has-the-source-coordinate
      (:instance acl2::m5d-active-attention-row-is-the-actual-flat-m1-mac
       (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
       (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
  :in-theory (union-theories '(natp unsigned-byte-p integer-range-p (:e expt))
      (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-rkv-cache-word-independent-of-nonram-arguments
 (equal (loghead 16 (acl2::tp-read (list (if v :vc :kc) ell j lane) ram rom tape))
        (m5d-rkv-m1-word v ell j lane ram))
 :hints (("Goal" :cases (v) :in-theory (e/d (m5d-rkv-m1-word acl2::tp-read) (acl2::tp-get))))))
(defthmd m5d-rkv-m1-selected-cache-operand
 (b* ((pc (if v 51 43)) (s (list 1 0 pc 0 i j k ell pos limit))
      (tx (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape)))
   (implies (s14-progress-domain s)
     (and (equal (car tx) :mac)
          (equal (car (nth 2 (cadr tx))) (list (if v :vc :kc) ell j (m5d-rkv-attention-lane i k)))
          (equal (loghead 16 (cadr (nth 2 (cadr tx)))) (m5d-rkv-m1-word v ell j (m5d-rkv-attention-lane i k) ram)))))
 :hints (("Goal" :use (
      (:instance m5d-rkv-cache-word-independent-of-nonram-arguments (lane (m5d-rkv-attention-lane i k)))
      (:instance m5d-rkv-active-mac-bounds (pc (if v 51 43)) (age 0))
      (:instance m5d-running-hardware-has-the-source-coordinate (pc (if v 51 43)) (age 0))
      (:instance acl2::m5d-active-attention-row-is-the-actual-flat-m1-mac (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::ram ram) (acl2::rom rom) (acl2::tape tape) (acl2::pc (if v 51 43)) (acl2::age 0))
      (:instance acl2::m5d-actual-m1-attention-decoded-flat-index (acl2::ell ell) (acl2::pos pos) (acl2::j j) (acl2::k k) (acl2::ram ram) (acl2::rom rom) (acl2::tape tape) (acl2::head i) (acl2::valuep v))
      (:instance acl2::m5d-actual-m1-attention-mac-consumes-cache (acl2::ell ell) (acl2::pos pos) (acl2::j j) (acl2::k k) (acl2::ram ram) (acl2::rom rom) (acl2::tape tape) (acl2::head i) (acl2::valuep v)))
    :in-theory (e/d (m5d-rkv-attention-lane)
         (m5d-rkv-cache-word-independent-of-nonram-arguments m5d-rkv-m1-word s14-progress-domain s14-progress-decode m5d-clock-signals-p acl2::m5d-live-coordinate-p acl2::m5d-cursor-transaction
          acl2::tp-attend acl2::tp-decode acl2::tp-transaction acl2::m5d-source-attention-read acl2::tp-read))
    :do-not-induct t)))
(defthmd m5d-rkv-current-layer-contains-the-original-physical-operand
 (b* ((pc (if v 51 43)) (s (list 1 0 pc 0 i j k ell pos limit))
      (bank (m5d-rkv-bank ell)) (row (m5d-rkv-row ell i j k)))
  (implies (and (booleanp v) (s14-progress-domain s) (m5d-rkv-valid-prefix (acl2::m5d-ordinal-at-clock s) prior ram))
   (equal (m5d-rkv-ram-word v bank 16 row prior) (m5d-rkv-m1-word v ell j (m5d-rkv-attention-lane i k) ram))))
 :hints (("Goal" :use ((:instance m5d-rkv-active-mac-bounds (pc (if v 51 43)) (age 0))
      m5d-rkv-attention-address-and-prior-store-ordinal
      (:instance acl2::m5d-cache-macs-see-the-current-complete-layer (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::pc (if v 51 43)) (acl2::age 0))
      (:instance m5d-rkv-valid-prefix-necc (q (list v ell j (m5d-rkv-attention-lane i k)))
         (frontier (acl2::m5d-ordinal-at-clock (list 1 0 (if v 51 43) 0 i j k ell pos limit)))))
    :in-theory (union-theories '(m5d-rkv-before m5d-rkv-agrees m5d-rkv-logical-word car-cons cdr-cons (:e equal))
                 (theory 'minimal-theory)) :do-not-induct t)))

(defthmd m5d-numeric-value-of-the-physical-36-bit-dsp-operand
 (implies (integerp word) (equal (m5d-rkv-signed-dsp-operand word) (loghead 36 (logext 16 word))))
 :hints (("Goal" :in-theory (enable m5d-rkv-signed-dsp-operand 4vec-sign-ext 4vec-concat 2vec-p 2vec->val
                                    4vec->lower 4vec->upper))))


(defthmd m5d-both-routed-attention-multipliers-consume-the-literal-m1-cache-operand
 (b* ((pc (if v 51 43)) (bank (m5d-rkv-bank ell)) (initial (list 1 0 pc 0 i j k ell pos limit))
      (first (s14-public-native-high prior 1 rx0)) (second (s14-public-native-high first 1 rx1))
      (tx (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape))
      (operand (cadr (nth 2 (cadr tx)))))
  (implies (and (booleanp v) (bitp dsp) (equal (m5d-vg-cursor-view prior) initial) (s14-progress-domain initial)
       (m5d-rkv-valid-prefix (acl2::m5d-ordinal-at-clock initial) prior ram)
       (m5d-rkv-healthy-clock prior rx0) (m5d-rkv-healthy-clock first rx1)
       (m5d-vg-uncancelled second rx2) (m5d-vg-healthy-contacts second rx2)
       (m5d-rkv-read-typing v bank prior rx0) (m5d-rkv-read-typing v bank first rx1)
       (m5d-rkv-issue-typing v dsp second rx2))
    (and (equal (car tx) :mac) (equal (m5d-rkv-issue-pin-enable dsp second rx2) 1)
         (equal (m5d-rkv-issue-pin-word dsp second rx2) (loghead 36 (logext 16 (loghead 16 operand)))))))
 :hints (("Goal" :use (m5d-routed-attention-fetch-to-issue-uses-the-original-physical-ram-word
           m5d-rkv-current-layer-contains-the-original-physical-operand m5d-rkv-m1-selected-cache-operand
           (:instance m5d-numeric-value-of-the-physical-36-bit-dsp-operand
             (word (loghead 16 (cadr (nth 2 (cadr (acl2::m5d-cursor-transaction (if v 51 43) i j k ell pos ram rom tape))))))))
    :in-theory (union-theories '((:t loghead)) (theory 'minimal-theory)) :do-not-induct t)))

