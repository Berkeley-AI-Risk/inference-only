(in-package "ACL2")

(include-book "stage-47/reached-product-rms-gain/reached-product-rms-gain" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-read tp-run-plan s14-reference-span m5d-computational-prefix-at-site (tau-system))))

(local
 (defthmd s260-rms-gain-starts-at-the-original-gain-block
  (implies (and (member-equal pc '(6 63 94)) (implies (equal pc 94) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc)) (plan (tp-rms gain :x 64 ell pos)))
      (and (equal (m5d-source-block pc ell pos) (cadddr plan))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (m5d-site-rms-region-prefix pc ell pos) (take 3 plan))))))
  :hints (("Goal" :cases ((equal pc 6) (equal pc 63) (equal pc 94))
    :in-theory (enable m5d-site-rms-gain m5d-site-rms-region-prefix m5d-source-block
               m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
               tp-position tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block
               nth nthcdr take)
    :do-not-induct t))))

(local
 (defthmd s260-rms-gain-prefix-follows-exactly-the-first-three-blocks
  (implies (and (member-equal pc '(6 63 94)) (natp pos) (implies (equal pc 94) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos)) (rom (stories260k-fixed-rom))
           (entry (s14-reached-rms-entry gain ell pos tape)))
      (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
             (s14-reference-span index 0 (cadddr plan)
                     (tp-run-plan (take 3 plan) entry rom tape) rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                     (rom (stories260k-fixed-rom)))
           s260-rms-gain-starts-at-the-original-gain-block)
    :in-theory (e/d (m5d-site-rms-gain m5d-site-rms-region-prefix s14-reached-rms-entry
                    s14-m1-layer-state m5d-run-plan-append)
                  (m5d-layout m5d-region-blocks m5d-source-block tp-layer tp-rms take))
    :do-not-induct t))))
(defthm s260-rms-gain-has-the-original-four-clock-row-index
 (implies (and (member-equal pc '(6 63 94)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp i) (< i 64) (natp ell) (< ell 5) (natp pos) (< pos 128)
         (implies (equal pc 94) (equal ell 0))
         (member-equal (m5d-site-rms-gain pc) '(:an :fn :final))
         (equal (m5d-pc-index pc ell pos i j k) (* 4 i))))
 :hints (("Goal" :cases ((equal pc 6) (equal pc 63) (equal pc 94))
   :in-theory (e/d (m5d-site-rms-gain m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index m5d-flat-index
                     m5d-pc-dim m5d-body-width m5d-within-block m5d-layout m5d-source-block m5d-local-blocks
                     m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend tp-head tp-block)
                    (m5d-pc-slot))
   :do-not-induct t)) :rule-classes nil)

(defthmd s260-a-reached-rms-gain-multiply-reads-a16-and-trained10
 (let* ((rom (stories260k-fixed-rom)) (g (m5d-site-rms-gain pc)) (index (m5d-pc-index pc ell pos i j k))
        (ram (m5d-computational-prefix-at-site pc index ell pos rom tape)))
  (implies (and (member-equal pc '(6 63 94)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp i) (natp ell) (signed-byte-p 16 (tp-read (list :x i) ram rom tape))
           (signed-byte-p 10 (tp-read (list :rom g ell 0 i) ram rom tape)))))
 :hints (("Goal" :do-not '(preprocess) :use
    (s260-rms-gain-has-the-original-four-clock-row-index
     (:instance s260-rms-gain-prefix-follows-exactly-the-first-three-blocks (index (m5d-pc-index pc ell pos i j k)))
     (:instance s14-trained-x-is-a16-at-every-ar-fn-or-final-rms-entry (q i) (gain (m5d-site-rms-gain pc)))
     (:instance s14-reached-rms-gain-row-preserves-the-original-x (gain (m5d-site-rms-gain pc)))
     (:instance s14-m1-fixed-weight-and-rotary-read-have-their-signed-widths (w (m5d-site-rms-gain pc))
        (r 0) (j i) (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos (stories260k-fixed-rom) tape))))
   :cases ((equal pc 6) (equal pc 63) (equal pc 94))
   :in-theory (e/d (s14-reached-rms-coordinate m5d-site-rms-gain)
          (stories260k-fixed-rom (:e stories260k-fixed-rom) tp-read tp-run-plan tp-rms take s14-reference-span
           signed-byte-p m5d-live-coordinate-p m5d-computational-prefix-at-site m5d-pc-index s14-reached-rms-entry))
   :do-not-induct t)))
