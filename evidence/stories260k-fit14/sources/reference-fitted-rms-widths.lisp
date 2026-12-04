(in-package "ACL2")
(include-book "reference-fitted-region-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-rms-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
                         tp-run-plan tp-run-block tp-count tp-read tp-write tp-decode
                         s14-reference-span s14-run-token-prefix s14-reset-layer-entry (tau-system))))

(defund m5d-site-rms-gain (pc)
  (cond ((< pc 9) :an) ((< pc 66) :fn) (t :final)))

(defund m5d-site-rms-region-prefix (pc ell pos)
  (if (equal (m5d-site-rms-gain pc) :fn)
      (take 28 (tp-layer ell pos))
    nil))

(local
 (defthmd m5d-all-three-square-sites-have-their-exact-m1-block-and-earlier-plan
  (implies (and (member-equal pc '(3 60 91)) (implies (equal pc 91) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos)))
      (and (equal (m5d-source-block pc ell pos) (cadr plan))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (m5d-site-rms-region-prefix pc ell pos) (list (car plan)))))))
  :hints (("Goal" :cases ((equal pc 3) (equal pc 60) (equal pc 91))
    :in-theory (enable m5d-site-rms-gain m5d-site-rms-region-prefix m5d-source-block
               m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
               tp-position tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block
               nth nthcdr take)
    :do-not-induct t))))

(local
 (defthmd m5d-square-site-enters-at-the-original-rms-zero-seed
  (implies (and (member-equal pc '(3 60 91)) (natp pos) (implies (equal pc 91) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos))
           (rom (stories260k-fixed-rom))
           (entry (s14-reached-rms-entry gain ell pos tape)))
      (equal (m5d-computational-prefix-at-site pc i ell pos rom tape)
             (s14-reference-span i 0 (cadr plan)
                        (tp-run-block (tp-count (car plan)) (car plan) entry rom tape)
                        rom tape))))
  :hints (("Goal"
     :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                   (index i) (rom (stories260k-fixed-rom)))
           m5d-all-three-square-sites-have-their-exact-m1-block-and-earlier-plan)
     :expand ((:free (p ram) (tp-run-plan (list p) ram (stories260k-fixed-rom) tape))
              (:free (ram) (tp-run-plan nil ram (stories260k-fixed-rom) tape)))
     :in-theory (e/d (m5d-site-rms-gain m5d-site-rms-region-prefix
                         s14-reached-rms-entry s14-m1-layer-state m5d-run-plan-append)
                   (m5d-region-blocks m5d-source-block tp-layer tp-rms take))
     :do-not-induct t))))

(defthmd m5d-all-three-original-reached-square-accumulators-fit-the-fitted-bank
  (implies (and (member-equal pc '(3 60 91)) (natp pos) (natp i) (< i 64)
               (implies (equal pc 91) (equal ell 0)))
    (let* ((rom (stories260k-fixed-rom))
           (ram (m5d-computational-prefix-at-site pc i ell pos rom tape))
           (value (tp-read '(:ss) ram rom tape)))
      (and (signed-byte-p 48 value) (natp value) (<= value (* 1073741824 i)))))
  :hints (("Goal"
    :use (m5d-square-site-enters-at-the-original-rms-zero-seed
          (:instance s14-every-reached-rms-square-prefix-fits-the-physical-accumulator
                      (gain (m5d-site-rms-gain pc)) (n i)))
    :in-theory (enable s14-integer-between)
    :do-not-induct t)))
