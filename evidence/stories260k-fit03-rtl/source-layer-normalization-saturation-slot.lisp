(in-package "SV")
(include-book "source-layer-normalization-saturation-result"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-output-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-layer-rms-saturation-successor (pc lane ell pos limit)
  (if (equal lane 63)
      (list 1 0 (1+ pc) 0 0 0 0 ell pos limit)
    (list 1 0 (- pc 3) 0 (1+ lane) 0 0 ell pos limit)))

(local (fgl::def-fgl-thm s03-the-layer-saturation-retirement-advances-the-lane-or-enters-the-next-phase
  (implies (and (member-equal pc '(9 66)) (unsigned-byte-p 6 lane)
                (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                (s14-progress-domain (list 1 0 pc 7 lane 0 0 ell pos limit)))
    (equal (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91))
           (s03-layer-rms-saturation-successor pc lane ell pos limit)))
  :rule-classes nil))

(local (defthmd s03-the-first-two-released-layer-saturation-pins-are-their-actual-clock-prefix
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited waiting &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (pins (list fetch-pin wait-pin)))
    (implies (and (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0))
      (and (s03-released-uncancelled-core-pin-prefix-p pins prior common)
           (equal (s03-service-state-after-pins pins prior common) waited))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins fetch-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))))
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        endp car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-saturation-work-prefix-supplies-a-released-issue-pin
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common)))))
    (implies (and (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common))
      (and (equal (caar work) 1) (equal (s03-head-contact "cancel" pre) 0))))
  :hints (("Goal"
           :cases ((consp work))
           :use ((:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor (pins work)))
           :in-theory (union-theories '(len (:e equal) (:e binary-+)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-signed-layer-quotient-is-a-defined-encoded-word-for-fetch
  (unsigned-byte-p 64 (loghead 64 quotient))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd s03-a-layer-saturation-instruction-is-in-both-layer-data-frame-regions
  (implies (member-equal pc '(9 66))
    (and (< pc 98) (member-equal pc '(6 7 9 63 64 66)) (member-equal pc '(6 7 8 9 63 64 65 66))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e equal) (:e <)) (theory 'minimal-theory))))))

(local (defthmd s03-the-saturation-cursor-stays-in-the-progress-domain-at-age-seven
  (implies (s14-progress-domain (list 1 0 pc 0 lane 0 0 ell pos limit))
    (s14-progress-domain (list 1 0 pc 7 lane 0 0 ell pos limit)))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain car-cons cdr-cons
                                        (:e unsigned-byte-p) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-layer-saturation-clocks-normalize-one-lane-and-frame-the-layer-data
  (b* ((entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior)))
       (result (acl2::s14-m1-op :sat quotient 0 0)))
    (implies (and (member-equal pc '(9 66))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (signed-byte-p 64 quotient)
                  (equal (nth 2 (s03-normalization-scalars t prior)) (loghead 64 quotient)))
      (and (equal (s03-pre-head-saved-cursor next) (s03-layer-rms-saturation-successor pc lane ell pos limit))
           (s14-progress-domain (s03-pre-head-saved-cursor next))
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (if (equal probe lane) (loghead 16 result)
                    (s03-physical-final-normalization-word probe prior))))))
  :hints (("Goal"
           :use (s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                 s03-the-signed-layer-quotient-is-a-defined-encoded-word-for-fetch
                 s03-a-layer-saturation-instruction-is-in-both-layer-data-frame-regions
                 s03-the-saturation-cursor-stays-in-the-progress-domain-at-age-seven
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 lane 0 0 ell pos limit)))
                 (:instance s03-the-first-two-released-layer-saturation-pins-are-their-actual-clock-prefix
                            (fetch-pin (car pins)) (wait-pin (cadr pins)))
                 (:instance s03-the-saturation-work-prefix-supplies-a-released-issue-pin
                            (work (take 5 (cddr pins)))
                            (prior (s03-service-state-after-pins (list (car pins) (cadr pins)) prior common)))
                 (:instance stories260k-fit03-two-released-layer-saturation-intake-clocks-carry-the-physical-quotient-to-issue
                            (fetch-pin (car pins)) (wait-pin (cadr pins))
                            (issue-pin (car (take 5 (cddr pins)))))
                 (:instance stories260k-fit03-a-released-fast-layer-rms-prefix-frames-denominator-activation-and-normalized-words
                            (age 0) (pins (list (car pins) (cadr pins))))
                 (:instance stories260k-fit03-a-released-fast-layer-rms-prefix-frames-denominator-activation-and-normalized-words
                            (age 2) (pins (take 5 (cddr pins)))
                            (prior (s03-service-state-after-pins (list (car pins) (cadr pins)) prior common)))
                 (:instance stories260k-fit03-a-released-fast-prefix-preserves-the-instruction-before-retirement-and-holds-after-issue
                            (i lane) (j 0) (k 0) (age 2) (pins (take 5 (cddr pins)))
                            (prior (s03-service-state-after-pins (list (car pins) (cadr pins)) prior common)))
                 (:instance stories260k-fit03-a-released-layer-saturation-with-the-physical-quotient-writes-its-signed-normalized-word
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))
                            (prior (s03-service-state-after-pins (list (car pins) (cadr pins)) prior common)))
                 (:instance stories260k-fit03-the-released-layer-gain-division-and-saturation-clocks-preserve-the-saved-denominator-and-activation-bank
                            (age 7) (pin (car (nthcdr 5 (cddr pins))))
                            (prior (s03-service-state-after-pins (take 5 (cddr pins))
                                     (s03-service-state-after-pins (list (car pins) (cadr pins)) prior common) common)))
                 s03-the-layer-saturation-retirement-advances-the-lane-or-enters-the-next-phase)
           :in-theory (set-difference-theories
                        (union-theories '(len true-listp nth car-cons cdr-cons (:e member-equal)
                                          (:e unsigned-byte-p) (:e <) (:e equal) (:e zp) (:e natp) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
