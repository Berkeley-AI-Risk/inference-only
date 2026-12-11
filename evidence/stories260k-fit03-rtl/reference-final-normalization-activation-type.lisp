(in-package "ACL2")
(include-book "reference-sampled-head-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../stage-47/reached-rms/reached-rms" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-fresh-final-activation-bank-is-the-reached-final-rms-entry
  (implies (consp tape)
    (equal (s03-fresh-model-before-final-normalization (stories260k-fixed-rom) tape)
           (s14-reached-rms-entry :final 0 (1- (len tape)) tape)))
  :hints (("Goal"
           :in-theory (e/d (s03-fresh-model-before-final-normalization s14-reached-rms-entry len)
                           (s14-run-token-prefix stories260k-fixed-rom (:e stories260k-fixed-rom)))
           :do-not-induct t))))

(defthm stories260k-fit03-every-fresh-final-activation-is-a-signed-sixteen-bit-word
  (implies (and (consp tape) (unsigned-byte-p 6 lane))
    (signed-byte-p 16
      (tp-read (list :x lane)
               (s03-fresh-model-before-final-normalization (stories260k-fixed-rom) tape)
               (stories260k-fixed-rom) tape)))
  :hints (("Goal"
           :use (s03-the-fresh-final-activation-bank-is-the-reached-final-rms-entry
                 (:instance s14-trained-x-is-a16-at-every-ar-fn-or-final-rms-entry
                            (q lane) (gain :final) (ell 0) (pos (1- (len tape)))))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s14-reached-rms-entry tp-read stories260k-fixed-rom (:e stories260k-fixed-rom)
                            s03-fresh-model-before-final-normalization signed-byte-p))
           :do-not-induct t))
  :rule-classes nil)
