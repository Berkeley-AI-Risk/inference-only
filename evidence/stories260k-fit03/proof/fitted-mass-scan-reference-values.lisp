(in-package "SV")
(include-book "fitted-mass-scan-score-ownership"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The signed fitted maximum bounds every score in the scheduled scan.

(defthmd ts-mass-scan-folded-maximum-dominates-every-processed-score
  (implies (and (natp row) (posp rows) (< row rows))
           (<= (logext 40 (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame)))
               (logext 40 (ts-head-maximum-model-rows rows frame initial))))
  :hints (("Goal" :induct (ts-head-maximum-model-rows rows frame initial)
           :in-theory (union-theories '((:induction ts-head-maximum-model-rows)
                                        zp natp posp (:e natp) (:e posp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((equal row (1- rows)))
           :expand ((ts-head-maximum-model-rows rows frame initial))
           :in-theory (union-theories '(ts-head-maximum-pick-word
                                        zp natp posp (:type-prescription acl2::logext-type)
                                        (:e integerp) (:e natp) (:e posp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp posp (:e natp) (:e posp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

; Compose the owned score and maximum with the fitted mass lookup and write.

(fgl::def-fgl-thm ts-mass-scan-four-row-clocks-are-in-range
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 2 slot))
           (unsigned-byte-p 11 (+ (* 4 row) slot)))
  :rule-classes nil)

(local (in-theory (theory 'minimal-theory)))

(defthmd ts-mass-scan-read-window-uses-the-owned-score-and-maximum
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (n (* 4 row))
         (best (ts-head-maximum-model-rows 512 frame 0))
         (score (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (unsigned-byte-p 9 row) (< (+ 2 n) (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0))
             (ts-score-path-read-window-p
              (nth n mass-pins) (nth (+ 1 n) mass-pins) (nth (+ 2 n) mass-pins)
              (ts-head-arithmetic-slot-state n mass-pins entry) row best score)))
  :hints (("Goal"
           :use (ts-mass-scan-head-and-read-indices
                 ts-mass-scan-each-first-read-uses-this-steps-trained-score
                 (:instance ts-head-maximum-model-is-defined-after-row-zero (rows 512) (initial 0))
                 (:instance ts-mass-scan-four-row-clocks-are-in-range (slot 0))
                 (:instance ts-mass-scan-every-contact-follows-the-same-qualified-head (n (* 4 row)))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (n (* 4 row)) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (n (+ 1 (* 4 row))) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (n (+ 2 (* 4 row))) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n (* 4 row)) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n (+ 1 (* 4 row))) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-mass-scan-contacts-at ts-head-arithmetic-slot-env
                                        ts-score-path-read-window-p ts-control-live-phase-p
                                        bitops::unsigned-byte-p-of-loghead unsigned-byte-p integer-range-p
                                        natp nfix fix-of-number unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e posp) (:e integerp) (:e equal) (:e <) (:e expt) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-each-row-writes-the-mass-of-its-trained-score
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (n (* 4 row))
         (store (ts-head-arithmetic-slot-env (+ 3 n) mass-pins entry))
         (best (ts-head-maximum-model-rows 512 frame 0))
         (score (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame)))
         (mass (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (unsigned-byte-p 9 row) (< (+ 3 n) (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (member-equal plane '(0 1)))
             (and (ts-sampler-mass-store-selected-p store)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store)
                         (if (eql plane 0) mass 0)))))
  :hints (("Goal"
           :use (ts-mass-scan-read-window-uses-the-owned-score-and-maximum
                 (:instance ts-mass-scan-folded-maximum-dominates-every-processed-score (rows 512) (initial 0))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (n (+ 2 (* 4 row))) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (n (+ 3 (* 4 row))) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n (* 4 row)) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n (+ 1 (* 4 row))) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n (+ 2 (* 4 row))) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-score-path-addressed-score-supplies-the-fourth-edge-mass-store
                            (read-pins (nth (* 4 row) mass-pins))
                            (gap-pins (nth (+ 1 (* 4 row)) mass-pins))
                            (lookup-pins (nth (+ 2 (* 4 row)) mass-pins))
                            (store-pins (nth (+ 3 (* 4 row)) mass-pins))
                            (best (ts-head-maximum-model-rows 512 frame 0))
                            (score (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame)))
                            (prior (ts-head-arithmetic-slot-state (* 4 row) mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env unsigned-byte-p integer-range-p
                                        natp posp fix-of-number unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e posp) (:e integerp) (:e equal) (:e <) (:e expt) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Relate the stored numerical mass to the executable reference sampler.

(defthmd ts-mass-scan-table-is-the-fixed-reference-exponential
  (equal (exp-words)
         (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))
  :hints (("Goal"
           :in-theory (union-theories '((:e exp-words) (:e acl2::stories260k-fixed-rom)
                                        (:e acl2::tp-get) (:e car) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-trained-mass-equals-the-reference-sampler-mass
  (let* ((scores (ts-head-maximum-reference-score-vector pos ram tape))
         (best (ts-head-maximum-model-rows 512 frame 0))
         (score (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame))))
    (implies (and (unsigned-byte-p 9 row)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape))
             (equal (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words))
                    (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores)
                                   (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))))
  :hints (("Goal"
           :use (ts-head-logit-model-frame-produces-the-original-reference-score
                 ts-head-maximum-reference-score-vector-is-complete
                 ts-head-maximum-reference-vector-has-its-indexed-score
                 ts-mass-scan-table-is-the-fixed-reference-exponential
                 (:instance ts-head-maximum-model-fold-matches-the-reference-prefix (rows 512))
                 (:instance bitops::cancel-loghead-under-logext
                            (acl2::m 40) (acl2::n 40) (acl2::x (ts-head-logit-reference-row-score row pos ram tape)))
                 (:instance acl2::logext-identity
                            (acl2::size 40) (acl2::i (ts-head-logit-reference-row-score row pos ram tape))))
           :in-theory (union-theories '((:e posp) (:e nfix) (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-each-fitted-mass-write-agrees-with-the-reference-sampler
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (clock (+ 3 (* 4 row)))
         (store (ts-head-arithmetic-slot-env clock mass-pins entry))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (mass (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores)
                             (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (unsigned-byte-p 9 row) (< clock (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (member-equal plane '(0 1)))
             (and (ts-sampler-mass-store-selected-p store)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store)
                         (if (eql plane 0) mass 0)))))
  :hints (("Goal"
           :use (ts-mass-scan-each-row-writes-the-mass-of-its-trained-score
                 ts-mass-scan-trained-mass-equals-the-reference-sampler-mass)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))
