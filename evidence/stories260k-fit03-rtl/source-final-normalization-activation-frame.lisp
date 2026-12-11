(in-package "SV")
(include-book "source-final-normalization-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-x-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-canonical-final-normalization-cursor-gives-a-fitted-six-bit-activation-address
  (implies (and (member-equal pc '(90 91 92 93 94 95 96 97))
                (s14-progress-domain (list 1 0 pc age lane 0 0 0 pos pos))
                (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age lane 0 0 0 pos pos)))
    (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98)
         (unsigned-byte-p 7 age) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 lane)))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 0 pos pos)))
                 (:instance s03-a-reached-final-normalization-cursor-is-a-six-bit-lane-with-one-fixed-tape-position
                            (saved prior)))
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons
                                        member-equal (:e equal) (:e <) (:e unsigned-byte-p) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (retire (if (equal age (if (member-equal pc '(93 96)) 127 7)) 1 0)))
    (implies (and (member-equal pc '(90 91 92 93 94 95 96 97)) (unsigned-byte-p 6 probe)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list pc age lane 0 1 retire)))))
  :hints (("Goal"
           :use (s03-a-canonical-final-normalization-cursor-gives-a-fitted-six-bit-activation-address
                 stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 stories260k-fit03-the-released-final-normalization-memory-ports-follow-the-saved-cursor
                 (:instance stories260k-fit03-final-normalization-preserves-the-activation-bank-and-fetches-the-selected-lane
                            (column 0) (store (if (equal age (if (member-equal pc '(93 96)) 127 7)) 1 0))))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
