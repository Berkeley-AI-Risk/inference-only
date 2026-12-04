(in-package "ACL2")
(include-book "reference-fitted-rms-engine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-swiglu-divisor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-run-plan tp-run-block tp-read tp-write tp-transaction
              s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-reference-span-split m5d-computational-prefix-at-site
              m5d-prior-clock-blocks m5d-region-blocks m5d-source-block m5d-pc-index tp-rms tp-layer tp-head tp-attend (tau-system))))
(defthmd m5dp-adjacent-pc-within-one-block-is-one-original-transaction
 (let* ((old (m5d-computational-prefix-at-site pc index ell pos rom tape))
        (tx (tp-transaction (tp-decode (m5d-source-block pc ell pos) index) old rom tape)))
  (implies (and (natp index) (equal (m5d-source-block next ell pos) (m5d-source-block pc ell pos))
        (equal (m5d-prior-clock-blocks next ell pos) (m5d-prior-clock-blocks pc ell pos)))
   (equal (m5d-computational-prefix-at-site next (1+ index) ell pos rom tape) (tp-write (nth 2 tx) (nth 3 tx) old))))
 :hints (("Goal" :use ((:instance s14-reference-span-split (n index) (m 1) (i 0)
       (block (m5d-source-block pc ell pos)) (ram (tp-run-plan (m5d-prior-clock-blocks pc ell pos) nil rom tape))))
   :expand ((:free (i ram) (s14-reference-span 1 i (m5d-source-block pc ell pos) ram rom tape))
            (:free (i ram) (s14-reference-span 0 i (m5d-source-block pc ell pos) ram rom tape)))
   :in-theory (e/d (m5d-computational-prefix-at-site) (tp-decode)) :do-not-induct t)))
(local (defthmd m5dp-radicand-pair-shares-the-original-schedule-block
 (implies (member-equal pc '(4 61 92))
  (let ((next (1+ pc)))
   (and (equal (m5d-source-block next ell pos) (m5d-source-block pc ell pos))
        (equal (m5d-prior-clock-blocks next ell pos) (m5d-prior-clock-blocks pc ell pos))
        (equal (m5d-pc-index pc ell pos 0 0 0) 0) (equal (m5d-pc-index next ell pos 0 0 0) 1))))
 :hints (("Goal" :cases ((equal pc 4) (equal pc 61) (equal pc 92))
  :in-theory (e/d (m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block m5d-within-block m5d-body-width m5d-layout
    m5d-local-blocks m5d-region-blocks m5d-source-region m5d-prior-clock-blocks m5d-previous-regions)
     (tp-layer tp-head)) :do-not-induct t))))
(local (defthmd m5dp-radicand-site-is-the-literal-scalar-operation
 (implies (member-equal pc '(4 61 92))
  (let ((tx (tp-transaction (tp-decode (m5d-source-block pc ell pos) 0) ram rom tape)))
    (and (equal (nth 2 tx) '(:den)) (equal (nth 3 tx) (+ 10737 (* 256 (tp-read '(:ss) ram rom tape)))))))
 :hints (("Goal" :cases ((equal pc 4) (equal pc 61) (equal pc 92))
  :in-theory (e/d (m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
       m5d-layout tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block tp-transaction tp-decode tp-loop-env tp-product tp-address
       tp-index tp-args tp-value s14-m1-op nth nthcdr) (tp-read tp-write))
  :do-not-induct t))))
(local (defthmd m5dp-integer-ss-and-raw-den-write
 (and (integerp (tp-read '(:ss) ram rom tape))
      (implies (integerp val) (equal (tp-read '(:den) (tp-write '(:den) val ram) rom tape) val)))
 :hints (("Goal" :in-theory (enable tp-read tp-write tp-get)))))
(local (defthmd m5dp-square-to-radicand-at-real-pcs
 (let* ((next (1+ pc)) (old (m5d-computational-prefix-at-site pc 0 ell pos rom tape))
       (after (m5d-computational-prefix-at-site next 1 ell pos rom tape)))
  (implies (member-equal pc '(4 61 92))
    (equal (tp-read '(:den) after rom tape) (+ 10737 (* 256 (tp-read '(:ss) old rom tape))))))
 :hints (("Goal" :use (m5dp-radicand-pair-shares-the-original-schedule-block
      (:instance m5dp-adjacent-pc-within-one-block-is-one-original-transaction (next (1+ pc)) (index 0))
      (:instance m5dp-radicand-site-is-the-literal-scalar-operation (ram (m5d-computational-prefix-at-site pc 0 ell pos rom tape))))
   :in-theory (e/d (m5dp-integer-ss-and-raw-den-write) (tp-decode)) :do-not-induct t))))
(defthmd m5dp-all-original-radicand-macs-receive-a-signed47-square-sum
 (let* ((rom (stories260k-fixed-rom)) (ix (m5d-pc-index pc ell pos 0 0 0)) (ram (m5d-computational-prefix-at-site pc ix ell pos rom tape)))
  (implies (and (member-equal pc '(4 61 92)) (natp ell) (natp pos) (< pos 128) (implies (equal pc 92) (equal ell 0)))
   (signed-byte-p 47 (tp-read '(:ss) ram rom tape))))
 :hints (("Goal" :cases ((equal pc 4) (equal pc 61) (equal pc 92))
    :use (m5dp-radicand-pair-shares-the-original-schedule-block (:instance m5dp-square-to-radicand-at-real-pcs (rom (stories260k-fixed-rom)))
       (:instance m5d-original-reached-radicand-is-u45-at-every-fitted-root-clock (pc (1+ pc))))
   :in-theory (e/d (signed-byte-p unsigned-byte-p m5dp-integer-ss-and-raw-den-write) (tp-decode)) :do-not-induct t)))
