(in-package "SV")
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-product-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-live-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-known-product-operand-needs-no-natural-fix
  (implies (unsigned-byte-p width word)
    (and (natp word) (equal (nfix word) word)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p nfix)))))

(local (defthmd s03-a-defined-product-low-bit-is-its-one-bit-crop
  (implies (unsigned-byte-p 64 bits)
    (equal (loghead 1 bits) (mod bits 2)))
  :hints (("Goal" :in-theory (enable loghead acl2::imod unsigned-byte-p integer-range-p)))))

(local (defthmd s03-product-observer-selects-the-same-low-bit-as-the-reference
  (implies (unsigned-byte-p 64 bits)
    (and (bitp (mod bits 2))
         (equal (s260-pin-word bits 1 nil) (mod bits 2))
         (equal (if (logbitp 0 bits) 1 0) (mod bits 2))))
  :hints (("Goal"
           :use (s03-a-defined-product-low-bit-is-its-one-bit-crop
                 (:instance bitops::logbitp-of-loghead-in-bounds (pos 0) (size 1) (i bits))
                 (:instance bitops::logbitp-0-of-bit (b (mod bits 2))))
           :in-theory (e/d (s260-pin-word 4vec-part-select 4vec-rsh 4vec-shift-core
                            4vec-zero-ext 4vec 2vec-p 2vec->val 4vec->upper 4vec->lower
                            acl2::integerp-of-mod-type acl2::bit->bool)
                           (loghead logbitp mod))))))

(local (defthmd s03-known-product-sum-shifts-by-one-with-the-reference-floor
  (implies (natp word)
    (equal (ash word -1) (floor word 2)))
  :hints (("Goal"
           :use ((:instance acl2::floor-normalize-denominator (acl2::i word) (acl2::j 2)))
           :in-theory (e/d (ash acl2::ifloor acl2::expt2)
                           (acl2::floor-normalize-denominator acl2::floor-of-*-of-/-and-1))))))

(local (defthmd s03-product-next-value-is-a-defined-forty-bit-word
  (implies (and (unsigned-byte-p 40 work) (unsigned-byte-p 40 total) (bitp bit))
    (unsigned-byte-p 40 (acl2::ts-product-step work total bit)))
  :hints (("Goal" :cases ((equal bit 1))
           :in-theory (enable acl2::ts-product-step bitp unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-source-product-addend-and-shift-equal-the-reference-accumulator-step
  (implies (and (unsigned-byte-p 40 work) (unsigned-byte-p 40 total) (unsigned-byte-p 64 bits))
    (equal (ash (+ work (if (logbitp 0 bits) total 0)) -1)
           (acl2::ts-product-step work total (mod bits 2))))
  :hints (("Goal"
           :cases ((logbitp 0 bits))
           :use (s03-product-observer-selects-the-same-low-bit-as-the-reference
                 (:instance s03-known-product-sum-shifts-by-one-with-the-reference-floor
                            (word (+ work (if (logbitp 0 bits) total 0)))))
           :in-theory (e/d (acl2::ts-product-step unsigned-byte-p integer-range-p)
                           (ash mod floor logbitp))
           :do-not-induct t))))

(local (defthmd s03-product-ready-state-provides-the-live-phase-and-defined-operands
  (implies (s03-saved-product-input-p saved)
    (and (equal (len saved) 18) (equal (car saved) 7)
         (s03-live-sampler-phase-p saved)
         (unsigned-byte-p 40 (nth 9 saved))
         (unsigned-byte-p 40 (nth 7 saved))
         (unsigned-byte-p 64 (nth 16 saved))
         (unsigned-byte-p 6 (nth 17 saved))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-saved-product-input-p s03-live-sampler-phase-p
                                        member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-actual-product-clock-stores-the-reference-next-accumulator
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (saved (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (work (nth 9 saved)) (total (nth 7 saved)) (bits (nth 16 saved)))
    (implies (and (s03-saved-product-input-p saved)
                  (equal (s03-measured-paths *s03-sampler-service-paths* pre)
                         (list 1 0 0 seed 0 index payload)))
      (equal (nth 9 after) (acl2::ts-product-step work total (mod bits 2)))))
  :hints (("Goal"
           :use (s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
                 (:instance s03-sampler-clock-with-inactive-write-enables-is-independent-of-the-payloads
                            (saved (s03-service-sampler-state prior)) (score payload)
                            (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-product-physical-update-reads-the-selected-next-words
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-product-ready-state-provides-the-live-phase-and-defined-operands
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-the-source-product-addend-and-shift-equal-the-reference-accumulator-step
                            (work (nth 9 (s03-service-sampler-state prior)))
                            (total (nth 7 (s03-service-sampler-state prior)))
                            (bits (nth 16 (s03-service-sampler-state prior)))))
           :in-theory (union-theories '(s03-configured-local-product-clock s03-product-registers cons-equal
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-reference-product-clock-records-the-consumed-bit-and-accumulator-step
  (b* ((index (acl2::tp-get :bit-index sampled))
       (bits (acl2::tp-get :draw-bits sampled))
       (total (acl2::tp-get :total sampled))
       (work (acl2::tp-get :target sampled)))
    (implies (and (equal (acl2::tp-get :phase sampled) :multiply)
                  (unsigned-byte-p 6 index) (unsigned-byte-p 64 bits)
                  (unsigned-byte-p 40 total) (unsigned-byte-p 40 work))
      (equal (mv-nth 1 (acl2::ts-sample-clock rom sampled))
             (list (list :multiply-bit (acl2::tp-get :owner sampled) index (mod bits 2) total work
                         (acl2::ts-product-step work total (mod bits 2)))))))
  :hints (("Goal"
           :use ((:instance s03-a-known-product-operand-needs-no-natural-fix
                            (width 6) (word (acl2::tp-get :bit-index sampled)))
                 (:instance s03-a-known-product-operand-needs-no-natural-fix
                            (width 64) (word (acl2::tp-get :draw-bits sampled)))
                 (:instance s03-a-known-product-operand-needs-no-natural-fix
                            (width 40) (word (acl2::tp-get :total sampled)))
                 (:instance s03-a-known-product-operand-needs-no-natural-fix
                            (width 40) (word (acl2::tp-get :target sampled))))
           :in-theory (union-theories '(acl2::ts-sample-clock nth mv-nth member-equal car-cons cdr-cons
                                        (:e zp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-physical-product-effect-reports-the-actual-consumed-bit-and-post-clock-work
  (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                (equal (s03-sampler-effect-word "phase" 4 nil pre) 7)
                (equal (s03-sampler-effect-word "bit_index" 6 nil pre) index)
                (equal (s03-sampler-effect-word "draw_bits" 1 nil pre) bit)
                (equal (s03-sampler-effect-word "total" 40 nil pre) total)
                (equal (s03-sampler-effect-word "target_work" 40 nil pre) work)
                (equal (s03-sampler-effect-word "target_work" 40 nil post) (acl2::ts-product-step work total bit)))
    (equal (s03-observed-sampler-phase-effects pre post owner)
           (list (list :multiply-bit owner index bit total work (acl2::ts-product-step work total bit)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-phase-effects (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-product-vector-phase-is-register-zero
  (equal (nth 0 saved) (car saved))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s03-observed-multiply-clock-matches-the-reference-bit-and-accumulator
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (saved (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (bits (acl2::tp-get :draw-bits sampled))
       (total (acl2::tp-get :total sampled))
       (work (acl2::tp-get :target sampled)))
    (implies (and (s03-saved-product-input-p saved)
                  (equal (acl2::tp-get :phase sampled) :multiply)
                  (equal (nth 17 saved) (acl2::tp-get :bit-index sampled))
                  (equal (nth 16 saved) bits) (equal (nth 7 saved) total) (equal (nth 9 saved) work)
                  (equal (s03-measured-paths *s03-sampler-service-paths* pre)
                         (list 1 0 0 seed 0 index payload)))
      (and (equal (nth 9 after) (acl2::ts-product-step work total (mod bits 2)))
           (equal (s03-observed-sampler-phase-effects pre post (acl2::tp-get :owner sampled))
                  (mv-nth 1 (acl2::ts-sample-clock rom sampled))))))
  :hints (("Goal"
           :use (s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
                 s03-actual-product-clock-stores-the-reference-next-accumulator
                 s03-reference-product-clock-records-the-consumed-bit-and-accumulator-step
                 (:instance s03-product-ready-state-provides-the-live-phase-and-defined-operands
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-released-sampler-input-vector-gives-the-observed-control-pins
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (score payload))
                 (:instance s03-product-observer-selects-the-same-low-bit-as-the-reference
                            (bits (acl2::tp-get :draw-bits sampled)))
                 (:instance s03-product-next-value-is-a-defined-forty-bit-word
                            (work (acl2::tp-get :target sampled)) (total (acl2::tp-get :total sampled))
                            (bit (mod (acl2::tp-get :draw-bits sampled) 2)))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (index 16) (name "draw_bits") (width 1) (signedp nil))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (index 0) (name "phase") (width 4))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (index 17) (name "bit_index") (width 6))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (index 7) (name "total") (width 40))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (index 9) (name "target_work") (width 40))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (observation (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (index 9) (name "target_work") (width 40))
                 (:instance s03-physical-product-effect-reports-the-actual-consumed-bit-and-post-clock-work
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (index (acl2::tp-get :bit-index sampled)) (bit (mod (acl2::tp-get :draw-bits sampled) 2))
                            (total (acl2::tp-get :total sampled)) (work (acl2::tp-get :target sampled))
                            (owner (acl2::tp-get :owner sampled))))
           :in-theory (union-theories '(s03-product-vector-phase-is-register-zero (:e len) (:e posp)
                                        (:e zp) (:e binary-+) (:e equal) (:e cons) (:e natp) (:e <)
                                        (:e unsigned-byte-p) (:e nth) (:type-prescription mod))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
