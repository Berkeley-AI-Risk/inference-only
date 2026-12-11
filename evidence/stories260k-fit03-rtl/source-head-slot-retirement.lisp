(in-package "SV")
(include-book "source-head-slot-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-carry-window"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-tied-logit-slot-issue-state (prior pins)
  (b* (((mv next & &) (s03-tied-logit-fetch-window prior (nth 0 pins) (nth 1 pins))))
    next))

(defund s03-tied-logit-slot-add-state (prior pins)
  (b* (((mv next & & &) (s03-tied-logit-issue-clock-window
                         (nth 2 pins) (nth 3 pins) (nth 4 pins) (s03-tied-logit-slot-issue-state prior pins)
                         (s260-source-configuration))))
    next))

(defund s03-tied-logit-slot-hold-state (prior pins)
  (b* (((mv next & &) (s03-trained-work-edge (s03-tied-logit-slot-add-state prior pins) (nth 5 pins))))
    next))

(defund s03-tied-logit-slot-retire-state (prior pins)
  (b* (((mv next & &) (s03-trained-work-edge (s03-tied-logit-slot-hold-state prior pins) (nth 6 pins))))
    next))

(defund s03-tied-logit-slot-observations (prior pins)
  (b* (((mv issue pre0 pre1) (s03-tied-logit-fetch-window prior (nth 0 pins) (nth 1 pins)))
       ((mv & pre2 pre3 pre4) (s03-tied-logit-issue-clock-window
                              (nth 2 pins) (nth 3 pins) (nth 4 pins) issue (s260-source-configuration)))
       ((mv & pre5 &) (s03-trained-work-edge (s03-tied-logit-slot-add-state prior pins) (nth 5 pins)))
       ((mv & pre6 &) (s03-trained-work-edge (s03-tied-logit-slot-hold-state prior pins) (nth 6 pins)))
       ((mv & pre7 &) (s03-trained-work-edge (s03-tied-logit-slot-retire-state prior pins) (nth 7 pins))))
    (list pre0 pre1 pre2 pre3 pre4 pre5 pre6 pre7)))

(defun s03-released-tied-logit-observations-p (observations age row col)
  (if (endp observations) t
    (and (s03-released-tied-logit-clock-p (car observations) age row col)
         (s03-released-tied-logit-observations-p (cdr observations) (1+ age) row col))))

(local (defthmd s03-both-intermediate-rails-fit-on-every-tied-logit-edge
  (s03-tied-logit-hold-registers-fit-p prior)
  :hints (("Goal"
           :use (stories260k-fit03-the-compiled-mac-accumulator-and-product-always-fit-their-four-state-register-widths)
           :in-theory (union-theories '(s03-tied-logit-hold-registers-fit-p) (theory 'minimal-theory))))))

(local (defthmd s03-retirement-controls-have-their-compiled-bit-widths
  (implies (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
                                                         (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)))
  :hints (("Goal"
           :in-theory (enable s03-four-state-words-fit-the-declared-widths-p s03-measured-paths
                              s03-bit-contact-components-fit-p s03-head-contact bitp)))))

(local (defthmd s03-cropping-a-defined-mac-word-to-forty-bits-gives-its-numeric-low-word
  (implies (integerp word)
    (equal (4vec-zero-ext 40 word) (loghead 40 word)))
  :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec
                                     2vec-p 2vec->val)))))

(local (defthm s03-the-tied-logit-mac-word-is-an-integer
  (integerp (s03-tied-logit-mac-word dot coefficient activation))
  :hints (("Goal" :in-theory (enable s03-tied-logit-mac-word)))
  :rule-classes :type-prescription))

(local (defthmd s03-a-released-tied-logit-observation-supplies-the-head-state-and-coordinate-widths
  (implies (s03-released-tied-logit-clock-p pre age row col)
    (and (s03-released-head-state-p pre 99 age row col)
         (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 col)))
  :hints (("Goal" :in-theory (enable s03-released-tied-logit-clock-p)))))

(local (defthmd s03-mv-position-of-a-constructed-list
  (equal (mv-nth index (cons first rest))
         (if (zp index) first (mv-nth (1- index) rest)))
  :hints (("Goal" :in-theory (enable mv-nth)))))

(defthm stories260k-fit03-a-complete-released-tied-logit-slot-retires-the-mac-of-the-physical-fetched-words
  (b* ((observations (s03-tied-logit-slot-observations prior pins))
       (end (mv-nth 0 (s03-trained-work-edge (s03-tied-logit-slot-retire-state prior pins) (nth 7 pins))))
       (dot (s03-physical-logit-row row prior))
       (activation (s03-physical-final-normalization-word col prior))
       (weight (loghead 10 (nth (+ (* 64 row) col) (s260-trained-rom-words :weights))))
       (reference (loghead 40 (+ (logext 40 dot) (* (logext 10 weight) (logext 16 activation))))))
    (implies (and (s03-released-tied-logit-observations-p observations 0 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 16 activation))
      (and (equal (s03-physical-logit-row row end) reference)
           (implies (equal col 63)
             (equal (s03-measured-paths '("score_write" "score_index" "score")
                     (mv-nth 1 (s03-configured-source-edge
                                 (s03-tied-logit-slot-retire-state prior pins) (nth 7 pins) (s260-source-configuration))))
                    (list 1 row reference))))))
  :hints (("Goal"
           :do-not '(preprocess)
           :use ((:instance stories260k-fit03-two-released-head-fetch-clocks-deliver-the-saved-dot-trained-weight-and-normalized-activation
                            (fetch-pins (nth 0 pins)) (wait-pins (nth 1 pins)))
                 (:instance stories260k-fit03-the-released-tied-mac-window-delivers-the-computed-word-through-retirement
                            (prior (s03-tied-logit-slot-issue-state prior pins))
                            (issue-pins (nth 2 pins)) (product-pins (nth 3 pins)) (add-pins (nth 4 pins))
                            (hold5-pins (nth 5 pins)) (hold6-pins (nth 6 pins)) (retire-pins (nth 7 pins))
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                            (env (s03-source-edge-environment (s03-tied-logit-slot-retire-state prior pins)
                                                            (nth 7 pins) (s260-source-configuration))))
                 (:instance s03-retirement-controls-have-their-compiled-bit-widths
                            (pre (mv-nth 1 (s03-trained-work-edge (s03-tied-logit-slot-retire-state prior pins) (nth 7 pins)))))
                 (:instance s03-a-released-tied-logit-observation-supplies-the-head-state-and-coordinate-widths
                            (pre (mv-nth 1 (s03-trained-work-edge (s03-tied-logit-slot-retire-state prior pins) (nth 7 pins))))
                            (age 7))
                 (:instance stories260k-fit03-a-released-head-clock-updates-only-the-selected-dot-row-and-reads-its-saved-dot-and-activation
                            (env (s03-source-edge-environment (s03-tied-logit-slot-retire-state prior pins)
                                                            (nth 7 pins) (s260-source-configuration)))
                            (pc 99) (age 7) (column col) (logit-probe row) (norm-probe col))
                 (:instance stories260k-fit03-the-retired-tied-logit-word-is-the-low-forty-bits-of-the-reference-multiply-add
                            (dot (s03-physical-logit-row row prior)) (activation (s03-physical-final-normalization-word col prior))
                            (coefficient (loghead 10 (nth (+ (* 64 row) col) (s260-trained-rom-words :weights))))))
           :in-theory (set-difference-theories
                       (union-theories '(s03-tied-logit-slot-observations s03-tied-logit-slot-issue-state
                                        s03-tied-logit-slot-add-state s03-tied-logit-slot-hold-state s03-tied-logit-slot-retire-state
                                        s03-trained-work-edge s03-configured-source-edge s03-released-tied-logit-observations-p
                                        s03-both-intermediate-rails-fit-on-every-tied-logit-edge
                                        s03-cropping-a-defined-mac-word-to-forty-bits-gives-its-numeric-low-word
                                        s03-tied-logit-fetch-window s03-tied-logit-issue-clock-window
                                        bitops::unsigned-byte-p-of-loghead s03-the-tied-logit-mac-word-is-an-integer
                                        (:e nfix) (:e <) (:e equal) (:e svar) (:e bitp) (:e zp) (:e +) (:e endp)
                                        s03-mv-position-of-a-constructed-list car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
                       '((:definition mv-nth) (:definition nth)))))
  :rule-classes nil)
