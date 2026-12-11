(in-package "SV")
(include-book "source-opening-tape-quiet"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-opening-reference-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-released-opening-from-idle-sampling-prepares-the-reference-activation-bank-at-pc-two
  (b* ((common (s260-source-configuration))
       (next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 0 0 0 0 0 0 pos limit))
       (end (list 1 0 2 0 0 0 0 0 pos limit))
       (sampler (s03-service-sampler-state prior))
       (token (nth pos tape))
       (rom (acl2::stories260k-fixed-rom))
       (ref (acl2::s03-reference-position-after-token-and-embedding pos ram rom tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 520)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (bitp (cadr (car pins))) (bitp (cadr (cadr pins)))
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0)
                  (s03-saved-tape-matches-logical-tape-p tape prior) (< pos (len tape))
                  (unsigned-byte-p 9 token))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (car (s03-saved-scalar-words t next)) token)
           (s03-final-normalization-activation-bank-matches-p next ref rom tape))))
  :hints (("Goal"
           :use (stories260k-fit03-the-opening-run-delivers-the-trained-activations-with-the-tape-write-ports-derived-from-idle-sampling
                 stories260k-fit03-the-released-physical-opening-establishes-the-reference-activation-bank-for-the-first-rms)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
