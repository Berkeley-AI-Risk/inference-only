; Carry the literal original K/V argument through the fitted capture and hold.
(in-package "SV")

(include-book "native-intake-kv-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-cold-attention" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-kv-read-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(defund s14-intake-kv-reference (history start rom)
  (car (acl2::m5d-reference-cache-shadows-through history start rom (acl2::tp-reset) nil nil)))

(defund s14-intake-kv-original-argument (history start rom)
  (nth 2 (cadr (acl2::m5d-inflight rom (s14-intake-kv-reference history start rom)))))

(defund s14-intake-kv-source-aligned-p (v prior history start rom)
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (s14-intake-kv-pc v))
       (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view))
       (ref (s14-intake-kv-reference history start rom))
       (ram (acl2::tp-get :ram ref))
       (tape (acl2::tp-get :tape ref)))
    (and (acl2::m5d-live-coordinate-p pc 0 i j k ell pos limit)
         (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor view))
         (equal (len tape) (1+ limit))
         (m5d-rkv-valid-prefix (acl2::m5d-ordinal-at-clock view) prior ram)
         (equal (acl2::m5d-inflight rom ref)
                (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape)))))

(defund s14-intake-kv-prefix-p (v prior rx0 rx1 rx2 history start rom)
  (and (s14-intake-kv-clock-p v prior rx0 rx1 rx2)
       (s14-intake-kv-source-aligned-p v prior history start rom)))

(defthmd s14-intake-kv-prefix-supplies-both-fitted-read-clocks
  (implies (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
     (and (s14-intake-kv-clock-p v prior rx0 rx1 rx2)
          (m5d-rkv-healthy-clock prior rx0)))
  :hints (("Goal"
           :in-theory (union-theories '(s14-intake-kv-prefix-p s14-intake-prefix-p
                                        s14-intake-kv-clock-p s14-reached-arithmetic-interval-p
                                        m5d-rkv-healthy-clock endp (:e endp) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(local
 (defthmd s14-intake-kv-original-argument-is-the-signed-fitted-ram-word
   (b* ((view (m5d-vg-cursor-view prior))
        (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view)) (ell (nth 7 view))
        (value (cadr (s14-intake-kv-original-argument history start rom))))
     (implies (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
       (and (signed-byte-p 16 value)
            (equal (m5d-rkv-ram-word v (m5d-rkv-bank ell) 16 (m5d-rkv-row ell i j k) prior)
                   (loghead 16 value))
            (equal (car (s14-intake-kv-original-argument history start rom))
                   (list (s14-intake-kv-role v) ell j (m5d-rkv-attention-lane i k))))))
   :hints (("Goal"
            :cases ((equal v t))
            :use ((:instance acl2::m5d-the-original-reached-attention-transaction-has-a-signed16-cache-argument
                             (acl2::history history) (acl2::rom rom)
                             (acl2::edge start) (acl2::pc (s14-intake-kv-pc v)) (acl2::age 0)
                             (acl2::i (nth 4 (m5d-vg-cursor-view prior)))
                             (acl2::j (nth 5 (m5d-vg-cursor-view prior)))
                             (acl2::k (nth 6 (m5d-vg-cursor-view prior)))
                             (acl2::ell (nth 7 (m5d-vg-cursor-view prior)))
                             (acl2::pos (nth 8 (m5d-vg-cursor-view prior)))
                             (acl2::limit (nth 9 (m5d-vg-cursor-view prior))))
                  (:instance m5d-rkv-m1-selected-cache-operand
                             (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                             (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                             (ram (acl2::tp-get :ram (s14-intake-kv-reference history start rom)))
                             (tape (acl2::tp-get :tape (s14-intake-kv-reference history start rom))))
                  (:instance m5d-rkv-current-layer-contains-the-original-physical-operand
                             (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                             (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                             (ram (acl2::tp-get :ram (s14-intake-kv-reference history start rom)))))
            :in-theory (union-theories '(s14-intake-kv-prefix-p s14-intake-kv-reference
                                         s14-intake-kv-original-argument
                                         s14-intake-kv-pc s14-intake-kv-role
                                         s14-intake-kv-source-aligned-p s14-intake-kv-clock-p
                                         s14-intake-prefix-p
                                         member-equal (:e member-equal) (:e equal) booleanp
                                         nth (:e nth) endp (:e endp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(defthmd s14-intake-kv-original-word-captures-at-age-zero-and-holds-at-age-one
  (b* ((bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))))
       (middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (value (cadr (s14-intake-kv-original-argument history start rom))))
    (implies (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
      (and (signed-byte-p 16 value)
           (equal (m5d-rkv-selector v middle) bank)
           (equal (m5d-rkv-selector v issue) bank)
           (equal (m5d-rkv-register-word v bank 16 middle) (loghead 16 value))
           (equal (m5d-rkv-register-word v bank 16 issue) (loghead 16 value)))))
  :hints (("Goal"
           :use (s14-intake-kv-prefix-supplies-both-fitted-read-clocks
                 s14-intake-kv-clock-p-captures-ram-word-and-selector-through-age-one
                 s14-intake-kv-original-argument-is-the-signed-fitted-ram-word)
           :in-theory (union-theories '(s14-intake-kv-prefix-p s14-intake-kv-clock-p s14-intake-prefix-p)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s14-intake-kv-signed-value-from-raw16
  (implies (and (signed-byte-p 16 value)
                (equal raw (loghead 16 value)))
           (equal (logext 16 raw) value))
  :hints (("Goal" :use ((:instance bitops::cancel-loghead-under-logext
                                   (acl2::m 16) (acl2::n 16) (acl2::x value)))
           :in-theory (e/d (acl2::logext-identity)
                           (bitops::cancel-loghead-under-logext loghead logext signed-byte-p)))))

(defthmd s14-intake-kv-original-word-discharges-the-packed-source-handoff
  (implies (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
           (s14-intake-special-source-p
             (s14-intake-kv-role v) 0 prior rx0 rx1 rx2
             (cadr (s14-intake-kv-original-argument history start rom))))
  :hints (("Goal"
           :use (s14-intake-kv-original-word-captures-at-age-zero-and-holds-at-age-one
                 (:instance s14-intake-kv-known-selected-word-supplies-the-packed-role
                            (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
                 (:instance s14-intake-kv-known-selected-word-supplies-the-packed-role
                            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
                 (:instance s14-intake-kv-signed-value-from-raw16
                            (raw (m5d-rkv-register-word v (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))) 16
                                   (s14-public-native-high prior 1 rx0)))
                            (value (cadr (s14-intake-kv-original-argument history start rom))))
                 (:instance s14-intake-kv-signed-value-from-raw16
                            (raw (m5d-rkv-register-word v (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))) 16
                                   (s14-intake-age-two-state prior rx0 rx1)))
                            (value (cadr (s14-intake-kv-original-argument history start rom)))))
           :in-theory (union-theories '(s14-intake-special-source-p s14-intake-kv-prefix-p s14-intake-kv-clock-p
                                        s14-intake-kv-role m5d-rkv-bank bitops::cancel-loghead-under-logext
                                        acl2::logext-identity (:t loghead) (:e bitp) (:e equal)
                                        member-equal (:e member-equal) (:e nth) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s14-intake-pc43-original-k-supplies-the-age-two-packed-source
  (implies (s14-intake-kv-prefix-p nil prior rx0 rx1 rx2 history start rom)
           (s14-intake-special-source-p :kc 0 prior rx0 rx1 rx2
             (cadr (s14-intake-kv-original-argument history start rom))))
  :hints (("Goal" :use ((:instance s14-intake-kv-original-word-discharges-the-packed-source-handoff (v nil)))
           :in-theory (union-theories '((:e s14-intake-kv-role)) (theory 'minimal-theory)))))

(defthmd s14-intake-pc51-original-v-supplies-the-age-two-packed-source
  (implies (s14-intake-kv-prefix-p t prior rx0 rx1 rx2 history start rom)
           (s14-intake-special-source-p :vc 0 prior rx0 rx1 rx2
             (cadr (s14-intake-kv-original-argument history start rom))))
  :hints (("Goal" :use ((:instance s14-intake-kv-original-word-discharges-the-packed-source-handoff (v t)))
           :in-theory (union-theories '((:e s14-intake-kv-role)) (theory 'minimal-theory)))))

(defthmd s14-intake-kv-original-word-is-the-signed-age-two-dsp-input
  (b* ((issue (s14-intake-age-two-state prior rx0 rx1))
       (value (cadr (s14-intake-kv-original-argument history start rom))))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                  (m5d-vg-healthy-contacts issue rx2)
                  (bitp dsp) (m5d-rkv-issue-typing v dsp issue rx2))
      (and (equal (m5d-rkv-issue-pin-enable dsp issue rx2) 1)
           (equal (m5d-rkv-issue-pin-word dsp issue rx2) (loghead 36 value)))))
  :hints (("Goal"
           :use (s14-intake-kv-original-word-captures-at-age-zero-and-holds-at-age-one
                 (:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
                            (pc (s14-intake-kv-pc v))
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
                 (:instance m5d-real-kv-issue-operand-and-enable-on-both-multiplier-ports
                            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2)
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
                 (:instance m5d-numeric-value-of-the-physical-36-bit-dsp-operand
                            (word (loghead 16 (cadr (s14-intake-kv-original-argument history start rom)))))
                 (:instance s14-intake-kv-signed-value-from-raw16
                            (raw (m5d-rkv-register-word v (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))) 16
                                   (s14-intake-age-two-state prior rx0 rx1)))
                            (value (cadr (s14-intake-kv-original-argument history start rom)))))
           :in-theory (union-theories '(s14-intake-kv-prefix-p s14-intake-kv-clock-p s14-intake-kv-pc
                                        m5d-rkv-reached m5d-rkv-bank (:t loghead)
                                        bitops::cancel-loghead-under-logext acl2::logext-identity
                                        (:e bitp) (:e equal) (:e posp) (:e nfix) (:e binary-+) (:e <))
                                     (theory 'minimal-theory))
           :do-not-induct t)))
