(in-package "SV")
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-carry-window"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-partial-dot-bound"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-compiled-carry-registers-meet-the-hold-window-widths
  (s03-tied-logit-hold-registers-fit-p saved)
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-compiled-mac-accumulator-and-product-always-fit-their-four-state-register-widths
                            (prior saved)))
           :in-theory (union-theories '(s03-tied-logit-hold-registers-fit-p) (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-mac-word-has-the-signed-value-of-its-low-forty-bits
  (implies (integerp raw)
    (equal (s260-pin-word raw 40 t) (logext 40 (loghead 40 raw))))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val)
           :do-not-induct t))))

(local (defthmd s03-the-tied-mac-result-and-rounded-score-share-the-exact-signed-multiply-add
  (b* ((dot (logext 40 old)) (weight (logext 10 coeff)) (act (logext 16 activation))
       (value (+ dot (* weight act))) (raw (s03-tied-logit-mac-word old coeff activation)))
    (implies (and (unsigned-byte-p 40 old) (unsigned-byte-p 10 coeff) (unsigned-byte-p 16 activation)
                  (acl2::s03-reference-head-partial-dot-fits-p col dot) (< col 64))
      (and (equal (s260-pin-word raw 40 t) value)
           (equal (logext 40 (loghead 40 value)) value)
           (acl2::s03-reference-head-partial-dot-fits-p (1+ col) value))))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-tied-reference-mac-advances-the-partial-dot-bound-without-forty-bit-overflow
                            (acl2::column col) (acl2::dot (logext 40 old)) (acl2::weight (logext 10 coeff))
                            (acl2::activation (logext 16 activation)))
                 (:instance stories260k-fit03-the-physical-tied-logit-word-decodes-to-the-exact-reference-accumulation-when-in-range
                            (dot old) (coefficient coeff)))
           :in-theory (e/d (s03-the-compiled-mac-word-has-the-signed-value-of-its-low-forty-bits
                            acl2::logext-identity acl2::signed-byte-p-logext)
                           (s260-pin-word acl2::s03-reference-head-partial-dot-fits-p
                            signed-byte-p unsigned-byte-p bitops::cancel-loghead-under-logext))
           :do-not-induct t))))

(make-event
  (b* ((work '(s03-tied-logit-issue-clock-window issue-pins product-pins add-pins prior common))
       (added `(mv-nth 0 ,work))
       (hold-edge `(s03-work-edge (s03-source-edge-environment ,added hold5-pins common)))
       (held `(mv-nth 0 ,hold-edge))
       (last-hold-edge `(s03-work-edge (s03-source-edge-environment ,held hold6-pins common)))
       (retiring-env `(s03-source-edge-environment (mv-nth 0 ,last-hold-edge) retire-pins common))
       (pre7 `(mv-nth 1 (s03-work-edge ,retiring-env)))
       (regs '(s03-physical-head-mac-registers prior))
       (old `(nth 0 ,regs)) (coeff `(nth 1 ,regs)) (activation `(nth 2 ,regs))
       (dot `(logext 40 ,old)) (weight `(logext 10 ,coeff)) (act `(logext 16 ,activation))
       (value `(+ ,dot (* ,weight ,act))))
    `(defthmd stories260k-fit03-the-released-tied-mac-retirement-observes-the-exact-signed-multiply-add
       (implies (and (s03-released-tied-logit-clock-p (mv-nth 1 ,work) 2 row col)
                     (s03-released-tied-logit-clock-p (mv-nth 2 ,work) 3 row col)
                     (s03-released-tied-logit-clock-p (mv-nth 3 ,work) 4 row col)
                     (s03-released-tied-logit-clock-p (mv-nth 1 ,hold-edge) 5 row col)
                     (s03-released-tied-logit-clock-p (mv-nth 1 ,last-hold-edge) 6 row col)
                     (s03-released-tied-logit-clock-p ,pre7 7 row col)
                     (unsigned-byte-p 40 ,old) (unsigned-byte-p 10 ,coeff) (unsigned-byte-p 16 ,activation)
                     (acl2::s03-reference-head-partial-dot-fits-p col ,dot))
         (and (equal (s260-pin-word (s03-head-contact "result" ,pre7) 40 t) ,value)
              (acl2::s03-reference-head-partial-dot-fits-p (1+ col) ,value)))
       :hints (("Goal"
                :use (stories260k-fit03-the-released-tied-mac-window-delivers-the-computed-word-through-retirement
                      (:instance s03-the-compiled-carry-registers-meet-the-hold-window-widths (saved ,added))
                      (:instance s03-the-compiled-carry-registers-meet-the-hold-window-widths (saved ,held))
                      (:instance s03-the-tied-mac-result-and-rounded-score-share-the-exact-signed-multiply-add
                                 (old ,old) (coeff ,coeff) (activation ,activation)))
                :in-theory (union-theories '(s03-released-tied-logit-clock-p unsigned-byte-p integer-range-p
                                             (:e expt) (:e equal) (:e binary-+) (:e <)) (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
