(in-package "ACL2")
(include-book "reference-fitted-rms-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
                         tp-run-plan tp-run-block tp-count tp-read tp-write tp-decode
                         s14-reference-span s14-run-token-prefix s14-reset-layer-entry
                         s14-m1-op m5d-computational-prefix-at-site (tau-system))))

(local
 (defthmd m5d-root-sites-use-the-one-literal-radicand-write-before-issue
   (implies (and (member-equal pc '(5 62 93)) (implies (equal pc 93) (equal ell 0)))
     (let* ((gain (m5d-site-rms-gain pc))
            (plan (tp-rms gain :x 64 ell pos)))
       (and (equal (m5d-source-block pc ell pos) (caddr plan))
            (equal (m5d-pc-index pc ell pos 0 0 0) 1)
            (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                   (append (m5d-site-rms-region-prefix pc ell pos) (take 2 plan))))))
   :hints (("Goal"
     :cases ((equal pc 5) (equal pc 62) (equal pc 93))
     :in-theory (enable m5d-site-rms-gain m5d-site-rms-region-prefix m5d-source-block
                m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
                m5d-pc-index m5d-flat-index m5d-within-block m5d-body-width m5d-pc-dim
                tp-position tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block
                nth nthcdr take)
     :do-not-induct t))))

(local
 (defthmd m5d-root-site-pre-issue-prefix-is-the-real-rms-radicand-stage
  (implies (and (member-equal pc '(5 62 93)) (natp pos) (implies (equal pc 93) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos))
           (rom (stories260k-fixed-rom))
           (entry (s14-reached-rms-entry gain ell pos tape)))
      (equal (m5d-computational-prefix-at-site pc 1 ell pos rom tape)
             (s14-reference-span 1 0 (caddr plan)
                                 (tp-run-plan (take 2 plan) entry rom tape)
                                 rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
             (index 1) (rom (stories260k-fixed-rom)))
           m5d-root-sites-use-the-one-literal-radicand-write-before-issue)
    :in-theory (e/d (m5d-site-rms-gain m5d-site-rms-region-prefix s14-reached-rms-entry s14-m1-layer-state m5d-run-plan-append)
                   (m5d-layout m5d-region-blocks m5d-source-block tp-layer tp-rms take))
    :do-not-induct t))))

(local
 (defthmd m5d-first-two-rms-blocks-end-with-the-exact-square-scan
   (let* ((plan (tp-rms gain :x 64 ell pos))
          (ss (s14-rms-scan (s14-rms-input-sequence 0 64 ram rom tape) 0)))
      (equal (tp-read '(:ss) (tp-run-plan (take 2 plan) ram rom tape) rom tape)
             ss))
   :hints (("Goal"
      :use ((:instance s14-real-rms-square-row-equals-mathematical-scan
                         (n 64) (ram (tp-write '(:ss) 0 ram)))
            s14-real-rms-initial-clear)
      :expand ((take 2 (tp-rms gain :x 64 ell pos))
               (take 1 (cdr (tp-rms gain :x 64 ell pos)))
               (:free (ram) (tp-run-plan (take 2 (tp-rms gain :x 64 ell pos)) ram rom tape)))
      :in-theory (e/d (s14-rms-input-sequence-ignores-square-writes s14-rms-row-count
                    s14-rms-scalar-reads-last-store tp-run-plan)
                 (s14-rms-scan s14-rms-input-sequence tp-rms tp-write tp-read tp-run-block tp-count))
      :do-not-induct t))))

(local
 (defthmd m5d-root-first-clock-writes-the-original-radicand
  (let ((block (caddr (tp-rms gain :x 64 ell pos))))
    (equal (s14-reference-span 1 0 block ram rom tape)
           (tp-write '(:den) (s14-m1-op :mac 10737 (tp-read '(:ss) ram rom tape) 256) ram)))
  :hints (("Goal"
     :expand ((s14-reference-span 1 0 (caddr (tp-rms gain :x 64 ell pos)) ram rom tape))
     :in-theory (e/d (s14-reference-span tp-rms tp-block tp-transaction tp-decode
                        tp-loop-env tp-product tp-address tp-index tp-args tp-value s14-m1-op)
                    (tp-read tp-write tp-count))
     :do-not-induct t))))

(defthmd m5d-original-reached-radicand-is-u45-at-every-fitted-root-clock
 (implies (and (member-equal pc '(5 62 93)) (natp ell) (natp pos) (< pos 128)
                (implies (equal pc 93) (equal ell 0)))
   (let* ((rom (stories260k-fixed-rom))
          (i (m5d-pc-index pc ell pos 0 0 0))
          (ram (m5d-computational-prefix-at-site pc i ell pos rom tape)))
     (unsigned-byte-p 45 (tp-read '(:den) ram rom tape))))
 :hints (("Goal"
   :use ((:instance s14-reached-rms-square-accumulator-radicand-and-gain-fit-for-all-three-rms-sites
            (q 0) (gain (m5d-site-rms-gain pc)))
         m5d-root-sites-use-the-one-literal-radicand-write-before-issue
         m5d-root-site-pre-issue-prefix-is-the-real-rms-radicand-stage
         (:instance m5d-first-two-rms-blocks-end-with-the-exact-square-scan
            (gain (m5d-site-rms-gain pc))
            (ram (s14-reached-rms-entry (m5d-site-rms-gain pc) ell pos tape))
            (rom (stories260k-fixed-rom))))
   :in-theory (e/d (m5d-root-first-clock-writes-the-original-radicand s14-den-scalar-reads-last-store
                    m5d-site-rms-gain)
                    (s14-rms-scan s14-rms-input-sequence s14-reached-rms-entry tp-rms tp-run-block
                    m5d-pc-index tp-write tp-read s14-m1-op unsigned-byte-p))
   :do-not-induct t)))
