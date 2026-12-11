(in-package "SV")
(include-book "source-layer-normalization-gain-and-scale"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-divide-and-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-saturation-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-fast-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-layer-saturation-slot-cannot-issue-to-either-iterative-engine
  (implies (and (unsigned-byte-p 8 pc) (member-equal pc '(9 66)) (unsigned-byte-p 7 pos))
    (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11))))
  :rule-classes nil))

(local (defthmd s03-the-released-layer-gain-and-divider-schedule-prepares-the-reference-quotient
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (list 1 0 (+ 3 pc) 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane) ram rom tape))
       (den (nth 1 (s03-normalization-scalars t prior)))
       (quotient (acl2::s14-m1-op :div (acl2::s14-rms-gained-numerator x gain) den 0)))
    (implies (and (member-equal pc '(6 63)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 144)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (signed-byte-p 48 den) (posp den) (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 quotient))
           (signed-byte-p 64 quotient)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 16) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-sixteen-released-layer-gain-and-scale-clocks-prepare-the-reference-divider-numerator
                            (engine :divider) (pins (take 16 pins)))
                 (:instance stories260k-fit03-a-layer-divider-slot-produces-the-signed-reference-quotient-and-preserves-the-activation-and-output-banks
                            (pc (+ 2 pc)) (pins (nthcdr 16 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 16 pins) prior (s260-source-configuration)))
                            (num (acl2::s14-rms-gained-numerator
                                  (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape)
                                  (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                                                 ram (acl2::stories260k-fixed-rom) tape)))))
           :cases ((equal pc 6))
           :in-theory (union-theories '(member-equal signed-byte-p unsigned-byte-p integer-range-p posp
                                        (:e <) (:e equal) (:e expt) (:e unary--) (:e binary-+) (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-152-released-layer-normalization-clocks-compute-the-reference-lane-and-preserve-the-other-words
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (s03-layer-rms-saturation-successor (+ 3 pc) lane ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior)))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane) ram rom tape)))
    (implies (and (member-equal pc '(6 63)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 152)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (signed-byte-p 48 den) (posp den) (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (if (equal probe lane)
                      (loghead 16 (acl2::s14-rms-gained-coordinate x gain den))
                    (s03-physical-final-normalization-word probe prior)))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 144) (common (s260-source-configuration)))
                 (:instance s03-the-released-layer-gain-and-divider-schedule-prepares-the-reference-quotient
                            (pins (take 144 pins)))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 lane 0 0 ell pos limit)))
                 (:instance s03-the-layer-saturation-slot-cannot-issue-to-either-iterative-engine (pc (+ 3 pc)))
                 (:instance stories260k-fit03-eight-released-layer-saturation-clocks-normalize-one-lane-and-frame-the-layer-data
                            (pc (+ 3 pc)) (pins (nthcdr 144 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 144 pins) prior (s260-source-configuration)))
                            (quotient (acl2::s14-m1-op :div
                                       (acl2::s14-rms-gained-numerator
                                        (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape)
                                        (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                                                       ram (acl2::stories260k-fixed-rom) tape))
                                       (nth 1 (s03-normalization-scalars t prior)) 0)))
                 (:instance stories260k-fit03-a-complete-released-fast-pre-head-instruction-preserves-either-idle-engine
                            (engine :divider) (pc (+ 3 pc)) (i lane) (j 0) (k 0)
                            (common (s260-source-configuration)) (pins (nthcdr 144 pins))
                            (prior (s03-service-state-after-pins (take 144 pins) prior (s260-source-configuration)))))
           :cases ((equal pc 6))
           :in-theory (union-theories '(acl2::s14-rms-gained-coordinate acl2::s14-saturated-ratio
                                        member-equal signed-byte-p unsigned-byte-p integer-range-p posp
                                        len true-listp nth car-cons cdr-cons
                                        (:e equal) (:e <) (:e expt) (:e unary--) (:e binary-+) (:e zp) (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
