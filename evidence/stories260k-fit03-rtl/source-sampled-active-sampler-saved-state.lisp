(in-package "SV")
(include-book "source-sampler-precommit-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-physical-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-prefix-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-sampled-tape-position-within-the-logical-capacity-fits-the-physical-address
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 128))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-single-released-sampler-pin-is-a-released-prefix
  (b* (((mv next pre &) (s03-configured-source-edge prior pin common)))
    (and (equal (s03-released-uncleared-sampling-pin-prefix-p (list pin) prior common)
                (s03-release-sampling-without-clear-p pre))
         (equal (s03-service-state-after-pins (list pin) prior common) next)))
  :hints (("Goal"
           :in-theory (enable s03-released-uncleared-sampling-pin-prefix-p
                              s03-service-state-after-pins)))))

(local (defthmd s03-the-defined-physical-generator-is-the-local-sampler-word-tuple
  (let ((saved (s03-service-sampler-state prior)))
    (and (equal (s03-saved-seed-and-generator prior) (s03-local-sampler-generator saved))
         (implies (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
           (s03-local-sampler-generator-defined-p saved))))
  :hints (("Goal"
           :use ((:instance s03-four-generator-projections-commute-with-the-local-sampler-evaluation
                            (expressions *s03-source-sampler-state-expressions*) (env prior)))
           :in-theory (union-theories '(s03-saved-seed-and-generator s03-service-sampler-state
                                        s03-seed-word-tuple-defined-p s03-local-sampler-generator-defined-p
                                        s03-local-sampler-generator nth car-cons cdr-cons (:e zp)
                                        (:e binary-+) (:e s03-work-low-equations) (:e len) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (clock `(s03-configured-source-edge prior pin ,common))
       (pre `(mv-nth 1 ,clock))
       (next `(mv-nth 0 ,clock))
       (saved '(s03-service-sampler-state prior))
       (after `(s03-service-sampler-state ,next))
       (budget `(s03-saved-local-sampler-clock-budget ,saved))
       (seed '(s03-saved-seed-and-generator prior))
       (probe `(s03-saved-tape-matches-logical-tape-p-witness tape ,next))
       (base `((s03-release-sampling-without-clear-p ,pre)
               (equal (car (s03-head-saved-cursor prior)) 0)
               (s03-sampled-numeric-timing-cut-ready-p ,saved)
               (< 1 ,budget))))
    `(progn
       (defthmd stories260k-fit03-a-released-preterminal-sampler-pin-maintains-the-parked-core-and-saved-generator-and-advances-the-budget
         (implies (and ,@base (s03-seed-word-tuple-defined-p ,seed))
           (and (equal (car (s03-head-saved-cursor ,next)) 0)
                (s03-sampled-numeric-timing-cut-ready-p ,after)
                (equal (s03-saved-local-sampler-clock-budget ,after) (1- ,budget))
                (equal (s03-saved-seed-and-generator ,next) ,seed)))
         :hints (("Goal"
                  :use ((:instance s03-a-single-released-sampler-pin-is-a-released-prefix (common ,common))
                        (:instance stories260k-fit03-released-and-uncleared-source-sampling-prefixes-establish-the-measured-active-history
                                   (pins (list pin)) (common ,common))
                        (:instance stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge
                                   (saved ,saved) (clocks 1))
                        (:instance stories260k-fit03-the-isolated-active-sampler-preserves-its-generator-until-the-last-clock
                                   (saved ,saved) (clocks 1))
                        s03-the-defined-physical-generator-is-the-local-sampler-word-tuple
                        (:instance s03-the-defined-physical-generator-is-the-local-sampler-word-tuple (prior ,next)))
                  :in-theory (union-theories '(car-cons cdr-cons len (:e len) (:e natp) (:e equal)
                                               (:e <) (:e not) (:e binary-+) (:e unary--))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-a-released-preterminal-sampler-pin-preserves-the-matching-logical-tape
         (implies (and ,@base (acl2::tp-pins-p (list pin))
                       (<= (len tape) 128) (s03-saved-tape-matches-logical-tape-p tape prior))
           (s03-saved-tape-matches-logical-tape-p tape ,next))
         :hints (("Goal"
                  :use ((:instance s03-a-single-released-sampler-pin-is-a-released-prefix (common ,common))
                        (:instance s03-a-sampled-tape-position-within-the-logical-capacity-fits-the-physical-address (probe ,probe))
                        (:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior) (probe ,probe))
                        (:instance stories260k-fit03-every-released-active-sampling-prefix-ending-before-completion-preserves-the-whole-physical-tape
                                   (pins (list pin)) (probe ,probe)))
                  :expand ((s03-saved-tape-matches-logical-tape-p tape ,next))
                  :in-theory (union-theories '(len car-cons cdr-cons (:e len) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
