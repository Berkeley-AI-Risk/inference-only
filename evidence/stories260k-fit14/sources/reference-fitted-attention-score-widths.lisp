; Bind the verified attention-read bounds to the canonical fitted-PC RAM.
(in-package "ACL2")

(include-book "reference-fitted-region-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "fitted-attention-score-site-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "reached-score-operand-widths" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-layer tp-attend tp-count tp-run-plan tp-run-block tp-read
                           s14-reference-span s14-reference-span-is-the-m1-block-suffix
                           m5d-computational-prefix-at-site m5d-layout take (tau-system))))

(local
 (defthmd m5d-the-first-three-attention-blocks-end-by-clearing-the-score-bank
   (let ((blocks (tp-attend ell pos)))
     (equal (take 3 blocks) (append (take 2 blocks) (list (nth 2 blocks)))))
   :hints (("Goal" :in-theory (enable tp-attend tp-block take nth)
     :do-not-induct t))))

(local
 (defthmd m5d-score-readers-start-at-the-proved-attention-phase-entries
   (implies (natp pos)
     (let* ((attend (tp-attend ell pos))
            (score-entry (s14-reached-score-entry ell pos rom tape))
            (prob-entry (s14-reached-probability-entry ell pos rom tape)))
       (and (equal (m5d-computational-prefix-at-site 43 index ell pos rom tape)
                   (s14-reference-span index 0 (nth 3 attend)
                     (s14-score-phase-state :clear ell pos score-entry rom tape) rom tape))
            (equal (m5d-computational-prefix-at-site 47 index ell pos rom tape)
                   (s14-reference-span index 0 (nth 5 attend) prob-entry rom tape)))))
   :hints (("Goal"
     :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
             (pc 43))
           (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
             (pc 47))
           m5d-score-mac-and-probability-difference-use-the-original-blocks
           m5d-the-first-three-attention-blocks-end-by-clearing-the-score-bank)
     :expand ((:free (block ram) (tp-run-plan (list block) ram rom tape))
              (:free (ram) (tp-run-plan nil ram rom tape)))
     :in-theory (e/d (m5d-run-plan-append s14-layer-before-kv s14-reached-attention-entry
                      s14-reached-score-entry s14-reached-probability-entry s14-attention-before-prob
                      s14-score-phase-state s14-score-phase-block)
                     (m5d-region-blocks m5d-source-block))
     :do-not-induct t))))

(defthmd m5d-live-pc43-original-score-read-fits-its-fitted-signed40-lane
  (implies (m5d-live-coordinate-p 43 age i j k ell pos limit)
    (let* ((index (m5d-pc-index 43 ell pos i j k))
           (ram (m5d-computational-prefix-at-site 43 index ell pos rom tape)))
      (signed-byte-p 40 (tp-read (list :score i j) ram rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-live-score-readers-use-the-selected-head-time-and-dot-coordinate (pc 43))
          (:instance m5d-score-readers-start-at-the-proved-attention-phase-entries
            (index (m5d-pc-index 43 ell pos i j k)))
          (:instance s14-score-mac-source-fits-signed40-at-every-actual-read (h i)))
    :in-theory (e/d (s14-att-mac-index)
                    (m5d-live-coordinate-p m5d-pc-index s14-score-phase-state
                     s14-reached-score-entry s14-reached-probability-entry signed-byte-p))
    :do-not-induct t)))

(defthmd m5d-live-pc47-original-score-and-max-reads-fit-the-fitted-signed-lanes
  (implies (m5d-live-coordinate-p 47 age i j k ell pos limit)
    (let* ((index (m5d-pc-index 47 ell pos i j k))
           (ram (m5d-computational-prefix-at-site 47 index ell pos rom tape)))
      (and (signed-byte-p 40 (tp-read (list :score i j) ram rom tape))
           (signed-byte-p 48 (tp-read (list :max i) ram rom tape)))))
  :hints (("Goal"
    :use ((:instance m5d-live-score-readers-use-the-selected-head-time-and-dot-coordinate (pc 47))
          (:instance m5d-score-readers-start-at-the-proved-attention-phase-entries
            (index (m5d-pc-index 47 ell pos i j k)))
          (:instance s14-probability-difference-source-values-fit-signed40-and-signed48-at-every-prefix
            (h i) (n (m5d-pc-index 47 ell pos i j k))))
    :in-theory (disable m5d-live-coordinate-p m5d-pc-index s14-score-phase-state
                        s14-reached-score-entry s14-reached-probability-entry signed-byte-p)
    :do-not-induct t)))
