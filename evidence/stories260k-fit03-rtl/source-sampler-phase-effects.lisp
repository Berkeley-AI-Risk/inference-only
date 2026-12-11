(in-package "SV")
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-physical-score-load"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-sampler-effect-word (name width signedp observation)
  (s260-pin-word (s260-pin (cons "sampler" name) observation) width signedp))

(defund s03-sampler-effect-rng (observation)
  (list (s03-sampler-effect-word "state_lo" 64 nil observation)
        (s03-sampler-effect-word "state_hi" 64 nil observation)))

(defund s03-observed-sampler-phase-effects (pre post owner)
  (b* ((reset-n (s260-pin "rst_n" pre))
       (clear (s260-pin "clear" pre))
       ((when (or (equal reset-n 0) (equal clear 1))) nil)
       ((unless (and (equal reset-n 1) (equal clear 0))) '((:unobserved-sampler-control)))
       (phase (s03-sampler-effect-word "phase" 4 nil pre))
       (row (s03-sampler-effect-word "row" 9 nil pre)))
    (case phase
      (0 nil)
      (1 (list (list :read-score owner row (s03-sampler-effect-word "row_data" 40 t post))))
      (2 (list (list :gap owner row
                     (s03-sampler-effect-word "maximum" 40 t pre)
                     (s03-sampler-effect-word "row_data" 40 t pre)
                     (s03-sampler-effect-word "difference" 40 nil post))))
      (3 (b* ((gap (s03-sampler-effect-word "difference" 40 nil pre))
              ((unless (natp gap)) '((:unobserved-mass-index)))
              (index (logtail 8 gap)))
           (list (list (if (< index 4096) :mass-lookup :mass-tail) owner row index
                       (s03-sampler-effect-word "mass" 31 nil post)))))
      (4 (b* ((mass (s03-sampler-effect-word "mass" 31 nil pre))
              (stored (if (natp row)
                          (s260-pin-word
                            (s03-read-physical-sampler-row row (s260-pin '("sampler" . "rows") post)) 40 nil)
                        :unobserved))
              (writes (case (s260-pin "score_write" pre)
                        (0 (list (list :mass-store owner row stored)))
                        (1 nil)
                        (otherwise '((:unobserved-mass-write))))))
           (append writes
             (list (list :mass-add owner
                         (s03-sampler-effect-word "total" 40 nil pre) mass
                         (s03-sampler-effect-word "total" 40 nil post))))))
      (5 (list (list :draw-sum owner (s03-sampler-effect-rng pre)
                     (s03-sampler-effect-word "sum_words" 64 nil post))))
      (6 (list (list :draw-word owner (s03-sampler-effect-rng pre)
                     (s03-sampler-effect-word "draw_bits" 64 nil post))))
      (7 (list (list :multiply-bit owner (s03-sampler-effect-word "bit_index" 6 nil pre)
                     (s03-sampler-effect-word "draw_bits" 1 nil pre)
                     (s03-sampler-effect-word "total" 40 nil pre)
                     (s03-sampler-effect-word "target_work" 40 nil pre)
                     (s03-sampler-effect-word "target_work" 40 nil post))))
      (8 (list (list :read-mass owner row (s03-sampler-effect-word "row_data" 40 nil post))))
      (9 (b* ((prefix (s03-sampler-effect-word "prefix" 40 nil pre))
              (mass (s03-sampler-effect-word "row_data" 40 nil pre))
              (target (s03-sampler-effect-word "target_work" 40 nil pre))
              (sum (s03-sampler-effect-word "prefix" 40 nil post))
              (crosses (if (and (natp prefix) (natp sum) (natp target))
                           (and (<= prefix target) (< target sum))
                         :unobserved-crossing))
              (events (list (list :cdf-cross owner row prefix mass target sum crosses))))
           (append events
             (case (s260-pin "done" pre)
               (0 nil)
               (1 (list (list :sample-commit owner (s03-sampler-effect-rng pre)
                              (s260-pin-word (s260-pin "winner" pre) 9 nil)
                              (s03-sampler-effect-rng post))))
               (otherwise '((:unobserved-sampler-done)))))))
      (otherwise (list (list :unobserved-sampler-phase phase))))))

(defconst *s03-sampler-effect-paths*
  '("rst_n" "clear" "done" "winner" "score_write"
    ("sampler" . "phase") ("sampler" . "row") ("sampler" . "row_data") ("sampler" . "maximum")
    ("sampler" . "difference") ("sampler" . "mass") ("sampler" . "total")
    ("sampler" . "sum_words") ("sampler" . "draw_bits") ("sampler" . "bit_index")
    ("sampler" . "target_work") ("sampler" . "prefix") ("sampler" . "state_lo") ("sampler" . "state_hi")
    ("sampler" . "rows")))

(defthmd s03-the-sampler-effect-observer-only-uses-probes-bound-to-the-source-machine
  (s03-known-measured-paths-p *s03-sampler-effect-paths* *s03-work-probe-equations*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p)) (theory 'minimal-theory)))))
