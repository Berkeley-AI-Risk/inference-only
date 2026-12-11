(in-package "SV")
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-draw-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reconstruct"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-sampler-draw-output-index-reads-the-saved-register
  (and (equal (nth 9 saved) (cadr (cddddr (cddddr saved))))
       (equal (nth 15 saved) (cadddr (cddddr (cddddr (cddddr saved)))))
       (equal (nth 16 saved) (car (cddddr (cddddr (cddddr (cddddr saved))))))
       (equal (nth 17 saved) (cadr (cddddr (cddddr (cddddr (cddddr saved)))))))
  :hints (("Goal" :in-theory (enable nth)))))

(defund s03-reference-draw-output-word (sampled)
  (b* ((rng (acl2::tp-get :rng sampled)) (lo (car rng)))
    (acl2::ts-u64 (if (equal (acl2::tp-get :phase sampled) :draw-sum)
                     (+ lo (cadr rng))
                   (+ (acl2::ts-rotl (acl2::tp-get :sum-words sampled) 17) lo)))))

(defthmd s03-draw-output-word-is-in-the-observed-unsigned-range
  (unsigned-byte-p 64 (s03-reference-draw-output-word sampled))
  :hints (("Goal" :in-theory (e/d (s03-reference-draw-output-word acl2::ts-u64) (loghead)))))

(local (defthmd s03-local-sampler-draw-clocks-save-the-reference-output-word
  (b* ((phase (car saved))
       (lo (nth 13 saved)) (hi (nth 14 saved))
       (draw-sum (equal phase 5))
       (after (s03-sampler-local-clock saved (list 1 0 0 seed 0 index payload) rom))
       (word (s03-reference-draw-output-word sampled)))
    (implies (and (equal (len saved) 18) (member-equal phase '(5 6))
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (acl2::tp-get :rng sampled) (list lo hi))
                  (equal (acl2::tp-get :phase sampled) (if draw-sum :draw-sum :draw-rot))
                  (or draw-sum
                      (and (unsigned-byte-p 64 (nth 15 saved))
                           (equal (acl2::tp-get :sum-words sampled) (nth 15 saved)))))
      (and (equal (car after) (if draw-sum 6 7))
           (equal (nth (if draw-sum 15 16) after) word)
           (or draw-sum (and (equal (nth 17 after) 0) (equal (nth 9 after) 0))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-local-sampler-clock-computes-the-sum-of-the-saved-rng-words
                            (score payload))
                 (:instance stories260k-fit03-local-sampler-clock-completes-the-draw-and-initializes-multiplication
                            (score payload)))
           :cases ((equal (car saved) 5))
           :in-theory (union-theories '(s03-select-sampler-field-expressions s03-reference-draw-output-word
                                        s03-sampler-draw-output-index-reads-the-saved-register
                                        car-cons cdr-cons cons-equal member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-reference-draw-clocks-report-the-current-rng-and-new-output
  (b* ((phase (acl2::tp-get :phase sampled)))
    (implies (member-equal phase '(:draw-sum :draw-rot))
      (equal (mv-nth 1 (acl2::ts-sample-clock rom sampled))
             (list (list (if (eq phase :draw-sum) :draw-sum :draw-word)
                         (acl2::tp-get :owner sampled) (acl2::tp-get :rng sampled)
                         (s03-reference-draw-output-word sampled))))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-draw-output-word acl2::ts-sample-clock
                                        mv-nth car-cons cdr-cons member-equal (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-physical-draw-observer-reports-the-measured-rng-and-new-output
  (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                (member-equal phase '(5 6))
                (equal (s03-sampler-effect-word "phase" 4 nil pre) phase)
                (equal (s03-sampler-effect-rng pre) rng)
                (equal (s03-sampler-effect-word (if (equal phase 5) "sum_words" "draw_bits") 64 nil post) word))
    (equal (s03-observed-sampler-phase-effects pre post owner)
           (list (list (if (equal phase 5) :draw-sum :draw-word) owner rng word))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-phase-effects member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-observed-draw-clocks-match-the-reference-at-the-saved-rng-and-draw-sum
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       (saved (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (phase (car saved))
       (draw-sum (equal phase 5)))
    (implies (and (member-equal phase '(5 6))
                  (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved))
                  (equal (acl2::tp-get :rng sampled) (list (nth 13 saved) (nth 14 saved)))
                  (equal (acl2::tp-get :phase sampled) (if draw-sum :draw-sum :draw-rot))
                  (or draw-sum
                      (and (unsigned-byte-p 64 (nth 15 saved))
                           (equal (acl2::tp-get :sum-words sampled) (nth 15 saved))))
                  (equal (s03-measured-paths *s03-sampler-service-paths* pre)
                         (list 1 0 0 seed 0 index payload)))
      (and (equal (nth (if draw-sum 15 16) after) (s03-reference-draw-output-word sampled))
           (equal (s03-observed-sampler-phase-effects pre post (acl2::tp-get :owner sampled))
                  (mv-nth 1 (acl2::ts-sample-clock rom sampled))))))
  :hints (("Goal"
           :use (s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
                 (:instance s03-saved-sampler-state-is-a-complete-register-list (env prior))
                 (:instance s03-released-sampler-input-vector-gives-the-observed-control-pins
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (score payload))
                 (:instance s03-local-sampler-draw-clocks-save-the-reference-output-word
                            (saved (s03-service-sampler-state prior)) (rom acl2::*s03-packed-sampling-image*))
                 s03-draw-output-word-is-in-the-observed-unsigned-range
                 s03-reference-draw-clocks-report-the-current-rng-and-new-output
                 (:instance s03-saved-rng-observation-is-the-pair-of-known-saved-state-words
                            (saved (s03-service-sampler-state prior))
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (name "phase") (index 0) (width 4))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (observation (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (name "sum_words") (index 15) (width 64))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (observation (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (name "draw_bits") (index 16) (width 64))
                 (:instance s03-physical-draw-observer-reports-the-measured-rng-and-new-output
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (phase (car (s03-service-sampler-state prior))) (rng (acl2::tp-get :rng sampled))
                            (word (s03-reference-draw-output-word sampled)) (owner (acl2::tp-get :owner sampled))))
           :cases ((equal (car (s03-service-sampler-state prior)) 5))
           :in-theory (union-theories '(nth member-equal (:e zp) (:e binary-+) (:e equal) (:e cons) (:e posp)
                                        (:e unsigned-byte-p) (:e nth) (:e natp) (:e <) (:e len))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
