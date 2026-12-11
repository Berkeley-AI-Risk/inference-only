(in-package "SV")
(include-book "source-layer-normalization-output-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-data-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-a-released-layer-gain-scale-or-divide-clock-preserves-the-normalized-bank
  (b* ((env (s03-source-edge-environment prior pin common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(6 7 8 63 64 65))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-physical-final-normalization-word probe next)
             (s03-physical-final-normalization-word probe prior))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (i lane) (j 0) (k 0))
                 (:instance stories260k-fit03-a-layer-rms-clock-writes-only-the-selected-normalized-word-on-saturation-retirement
                            (pins pin)
                            (retire (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
                                        1 0))))
           :in-theory (union-theories '(member-equal (:e unsigned-byte-p) (:e bitp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
