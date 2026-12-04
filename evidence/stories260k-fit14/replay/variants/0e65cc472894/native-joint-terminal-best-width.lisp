; Recover the exact signed terminal BEST sample from the common result bus
; and the width proved for the literal original retirement transaction.
(in-package "SV")

(include-book "native-terminal-effects" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-scalar-widths" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s14-reached-terminal-original-best-fits-the-fitted-signed-48-bit-word
  (implies (and (equal rom (acl2::stories260k-fixed-rom))
                (equal ref (car (acl2::m5d-reference-cache-shadows-through
                                  history start rom (acl2::tp-reset) nil nil)))
                (s14-aligned-terminal-service-clockp rom prior phase ref rx))
    (signed-byte-p 48 (s14-m1-final-best ref)))
  :hints (("Goal"
    :use (s14-aligned-terminal-clock-samples-the-original-pc103-transaction
          s14-aligned-terminal-service-clock-retires-the-original-max-entry
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (pins (list 1 rx)))
          (:instance acl2::m5ds-phase-run-has-old-busy
            (acl2::s ref) (acl2::pins (list 1 rx)))
          (:instance s14-every-reached-original-scalar-retirement-fits-the-actual-lane
            (bank :best) (history history) (edge start) (pc 103) (age 7) (i 511)
            (j 0) (k 0) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-aligned-terminal-service-clockp s14-m1-terminal-max-entry
          s14-joint-service-agrees m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
          s14-m1-final-best s14-event-cursor-can-complete acl2::nfix-when-natp
          (:e s14-scalar-m1-width) (:e assoc-equal) (:e posp) (:e equal)
          (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-terminal-result-bus-supplies-the-exact-signed-best-sample
  (let* ((pre (s14-public-native-pre prior 1 rx))
         (best (s14-m1-final-best ref)))
    (implies (and (equal rom (acl2::stories260k-fixed-rom))
                  (equal ref (car (acl2::m5d-reference-cache-shadows-through
                                    history start rom (acl2::tp-reset) nil nil)))
                  (s14-aligned-terminal-service-clockp rom prior phase ref rx)
                  (equal (s14-native-store-result-projection 64 pre) (loghead 64 best)))
      (equal (s14-retire-best-write-value pre) best)))
  :hints (("Goal"
    :use (s14-reached-terminal-original-best-fits-the-fitted-signed-48-bit-word
          (:instance s14-known-64-bit-writeback-supplies-the-exact-signed-best-observation
            (value (s14-m1-final-best ref))))
    :in-theory (union-theories '(s14-retire-best-write-value) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
