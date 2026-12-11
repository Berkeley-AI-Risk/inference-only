(in-package "SV")
(include-book "source-opening-activation-handoff"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-opening-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-complete-embedding-prefix-agrees-with-the-reference-opening-plan-at-any-activation-lane
  (b* ((rom (acl2::stories260k-fixed-rom))
       (ref (acl2::s03-reference-position-after-token-and-embedding pos ram rom tape))
       (token (nth pos tape))
       (x (acl2::tp-read (list :x lane) ref rom tape)))
    (implies (and (natp pos) (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane)
                  (s03-embedding-activation-prefix-matches-p 64 saved token ram tape))
      (and (signed-byte-p 16 x)
           (equal (s03-physical-pre-normalization-x-word lane saved) (loghead 16 x)))))
  :hints (("Goal"
           :use ((:instance s03-embedding-activation-prefix-matches-p-necc
                            (count 64) (token (nth pos tape)) (probe lane))
                 (:instance acl2::stories260k-fit03-the-reference-opening-plan-has-the-tape-token-and-all-sixty-four-trained-activations
                            (acl2::pos pos) (acl2::ram ram) (acl2::tape tape)
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::probe lane))
                 (:instance s03-the-fitted-embedding-coefficient-sign-extends-to-the-exact-reference-activation
                            (token (nth pos tape))))
           :in-theory (union-theories '(unsigned-byte-p signed-byte-p integer-range-p natp ifix
                                        (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-complete-embedding-prefix-is-the-physical-activation-bank-for-the-reference-first-rms
  (b* ((rom (acl2::stories260k-fixed-rom))
       (ref (acl2::s03-reference-position-after-token-and-embedding pos ram rom tape)))
    (implies (and (natp pos) (unsigned-byte-p 9 (nth pos tape))
                  (s03-embedding-activation-prefix-matches-p 64 saved (nth pos tape) ram tape))
      (s03-final-normalization-activation-bank-matches-p saved ref rom tape)))
  :hints (("Goal"
           :expand ((s03-final-normalization-activation-bank-matches-p saved
                      (acl2::s03-reference-position-after-token-and-embedding pos ram (acl2::stories260k-fixed-rom) tape)
                      (acl2::stories260k-fixed-rom) tape))
           :use ((:instance s03-the-complete-embedding-prefix-agrees-with-the-reference-opening-plan-at-any-activation-lane
                            (lane (s03-final-normalization-activation-bank-matches-p-witness saved
                                    (acl2::s03-reference-position-after-token-and-embedding pos ram (acl2::stories260k-fixed-rom) tape)
                                    (acl2::stories260k-fixed-rom) tape))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-physical-opening-establishes-the-reference-activation-bank-for-the-first-rms
  (b* ((common (s260-source-configuration))
       (next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 0 0 0 0 0 0 pos limit))
       (end (list 1 0 2 0 0 0 0 0 pos limit))
       ((mv after-fetch fetch &) (s03-trained-work-edge prior (car pins)))
       ((mv & waiting &) (s03-trained-work-edge after-fetch (cadr pins)))
       (token (nth pos tape))
       (rom (acl2::stories260k-fixed-rom))
       (ref (acl2::s03-reference-position-after-token-and-embedding pos ram rom tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 520)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (bitp (cadr (car pins))) (bitp (cadr (cadr pins)))
                  (s03-binary-tape-write-address-p fetch) (s03-binary-tape-write-address-p waiting)
                  (s03-saved-tape-matches-logical-tape-p tape prior) (< pos (len tape)) (unsigned-byte-p 9 token))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (car (s03-saved-scalar-words t next)) token)
           (s03-final-normalization-activation-bank-matches-p next ref rom tape))))
  :hints (("Goal"
           :use (stories260k-fit03-the-520-released-opening-clocks-deliver-the-logical-token-and-all-64-trained-activations
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 0 0 0 0 0 0 pos limit)))
                 (:instance s03-the-complete-embedding-prefix-is-the-physical-activation-bank-for-the-reference-first-rms
                            (saved (s03-service-state-after-pins pins prior (s260-source-configuration)))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp nth len true-listp
                                        car-cons cdr-cons (:e expt) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
