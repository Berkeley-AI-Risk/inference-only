(in-package "SV")
(include-book "source-sampler-precommit-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-prepared-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-physical-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-occupied-tape-address-fits-eleven-bits-including-the-128th-context-slot
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 129))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-a-released-preterminal-sampling-history-preserves-agreement-with-the-entire-logical-tape
  (b* ((common (s260-source-configuration))
       (saved (s03-service-sampler-state prior))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (acl2::tp-pins-p pins) (<= (len tape) 129)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-sampled-numeric-timing-cut-ready-p saved)
                  (s03-released-uncleared-sampling-pin-prefix-p pins prior common)
                  (< (len pins) (s03-saved-local-sampler-clock-budget saved))
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (s03-saved-tape-matches-logical-tape-p tape next)))
  :hints (("Goal"
           :expand ((s03-saved-tape-matches-logical-tape-p tape
                      (s03-service-state-after-pins pins prior (s260-source-configuration))))
           :use ((:instance s03-an-occupied-tape-address-fits-eleven-bits-including-the-128th-context-slot
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration)))))
                 (:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration)))))
                 (:instance stories260k-fit03-every-released-active-sampling-prefix-ending-before-completion-preserves-the-whole-physical-tape
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-a-prepared-sampler-starts-with-defined-timing-and-3138-clocks-remaining
  (implies (s03-local-sampling-entry-p scores saved)
    (and (s03-sampled-numeric-timing-cut-ready-p saved)
         (equal (s03-saved-local-sampler-clock-budget saved) 3138)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-entry-has-3138-clocks-left (bit-index (nth 17 saved))))
           :in-theory (union-theories '(s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                                        s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        s03-saved-local-sampler-clock-budget (:e member-equal)
                                        (:e equal) (:e not) (:e nth) (:e zp) nth car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-sampling-commit-observations-select-the-prior-and-configured-successor-tape
  (b* ((common (s260-source-configuration))
       ((mv next pre post) (s03-trained-work-edge prior pins))
       (inputs (s03-measured-tape-primitive-inputs pre)))
    (and (equal (svex-env-lookup "ram" inputs) (s03-saved-physical-tape-array prior))
         (equal (car (s03-measured-paths *s03-tape-next-ports* post)) (s03-saved-physical-tape-array next))
         (equal next (mv-nth 0 (s03-configured-source-edge prior pins common)))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-array-path*) (common (s260-source-configuration)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration))))
           :in-theory (e/d (s03-trained-work-edge s03-measured-tape-primitive-inputs s03-measured-paths
                            s03-saved-physical-tape-array svex-env-lookup-of-cons-split pairlis$
                            (:e s03-contact-saved-state-check-p))
                           (svex-env-lookup svexlist-eval s03-work-edge s03-source-edge-environment
                            s03-work-low-equations))))))

(local (defthmd s03-the-sampled-token-and-framed-earlier-words-build-the-extended-logical-tape
  (b* ((extended (append tape (list token)))
       (probe (s03-saved-tape-matches-logical-tape-p-witness extended next))
       (next-word (s260-physical-tape-word probe (s03-saved-physical-tape-array next)))
       (old-word (s260-physical-tape-word probe (s03-saved-physical-tape-array previous))))
    (implies (and (s03-saved-tape-matches-logical-tape-p tape previous)
                  (implies (and (natp probe) (< probe (len extended)))
                    (equal next-word (if (equal probe (len tape)) token old-word))))
      (s03-saved-tape-matches-logical-tape-p extended next)))
  :hints (("Goal"
           :expand ((s03-saved-tape-matches-logical-tape-p (append tape (list token)) next))
           :use ((:instance s03-saved-tape-matches-logical-tape-p-necc
                            (saved previous)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness (append tape (list token)) next))))
           :in-theory (e/d (acl2::len-of-append acl2::nth-of-append)
                           (s03-saved-physical-tape-array s260-physical-tape-word))
           :do-not-induct t))))

(local (defthmd s03-a-sample-commit-length-fits-the-counter-and-leaves-a-129-word-logical-span
  (implies (<= (len tape) 128)
    (and (unsigned-byte-p 8 (len tape)) (<= (len (append tape (list token))) 129)))
  :hints (("Goal"
           :in-theory (enable acl2::len-of-append unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-the-sample-commit-clock-extends-the-configured-prefix-by-one-pin
  (equal (s03-service-state-after-pins (append prefix (list pin)) prior common)
         (mv-nth 0 (s03-configured-source-edge (s03-service-state-after-pins prefix prior common) pin common)))
  :hints (("Goal"
           :induct (s03-service-state-after-pins prefix prior common)
           :in-theory (e/d (s03-service-state-after-pins) (s03-configured-source-edge))))))

(defund s03-prepared-sampler-reference-token (scores saved)
  (car (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                        (list (nth 13 saved) (nth 14 saved)))))

(defthm stories260k-fit03-a-complete-released-prepared-sample-extends-the-matching-logical-tape-and-advances-the-generator
  (b* ((common (s260-source-configuration))
       (history (append prefix (list pins)))
       (saved (s03-service-sampler-state prior))
       (boundary (s03-service-state-after-pins prefix prior common))
       ((mv next pre &) (s03-trained-work-edge boundary pins))
       (ports (s03-measured-tape-primitive-inputs pre))
       (read (svex-env-lookup "re" ports))
       (rng (list (nth 13 saved) (nth 14 saved)))
       (token (s03-prepared-sampler-reference-token scores saved)))
    (implies (and (acl2::tp-pins-p prefix) (equal (len prefix) 3137)
                  (s03-local-sampling-entry-p scores saved) (s03-local-sampler-generator-defined-p saved)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-released-uncleared-sampling-pin-prefix-p history prior common)
                  (bitp (car pins)) (bitp (cadr pins))
                  (<= (len tape) 128) (equal (svex-env-lookup "length" pre) (len tape))
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 (svex-env-lookup "pos" ports)))
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (and (s03-saved-tape-matches-logical-tape-p (append tape (list token)) next)
           (equal (s03-saved-seed-and-generator next)
                  (append (list (nth 11 saved) (nth 12 saved)) (acl2::ts-advance rng))))))
  :hints (("Goal"
           :use ((:instance s03-source-sampling-release-extends-through-the-final-edge
                            (common (s260-source-configuration)))
                 (:instance s03-a-prepared-sampler-starts-with-defined-timing-and-3138-clocks-remaining
                            (saved (s03-service-sampler-state prior)))
                 (:instance stories260k-fit03-a-released-preterminal-sampling-history-preserves-agreement-with-the-entire-logical-tape
                            (pins prefix))
                 (:instance s03-the-sampling-commit-observations-select-the-prior-and-configured-successor-tape
                            (prior (s03-service-state-after-pins prefix prior (s260-source-configuration))))
                 (:instance s03-a-sample-commit-length-fits-the-counter-and-leaves-a-129-word-logical-span
                            (token (s03-prepared-sampler-reference-token scores (s03-service-sampler-state prior))))
                 (:instance s03-the-sampled-token-and-framed-earlier-words-build-the-extended-logical-tape
                            (previous (s03-service-state-after-pins prefix prior (s260-source-configuration)))
                            (next (mv-nth 0 (s03-trained-work-edge
                                              (s03-service-state-after-pins prefix prior (s260-source-configuration)) pins)))
                            (token (s03-prepared-sampler-reference-token scores (s03-service-sampler-state prior))))
                 (:instance stories260k-fit03-a-prepared-released-uncleared-sampling-run-commits-the-reference-token-to-the-physical-tape
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     (append tape (list (s03-prepared-sampler-reference-token scores
                                                         (s03-service-sampler-state prior))))
                                     (mv-nth 0 (s03-trained-work-edge
                                                 (s03-service-state-after-pins prefix prior (s260-source-configuration)) pins)))))
                 (:instance s03-an-occupied-tape-address-fits-eleven-bits-including-the-128th-context-slot
                            (tape (append tape (list (s03-prepared-sampler-reference-token scores
                                                       (s03-service-sampler-state prior)))))
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     (append tape (list (s03-prepared-sampler-reference-token scores
                                                         (s03-service-sampler-state prior))))
                                     (mv-nth 0 (s03-trained-work-edge
                                                 (s03-service-state-after-pins prefix prior (s260-source-configuration)) pins)))))
                 (:instance stories260k-fit03-a-prepared-released-source-sampler-advances-the-physical-generator-exactly-on-commit
                            (pins (append prefix (list pins))) (common (s260-source-configuration)))
                 (:instance s03-the-sample-commit-clock-extends-the-configured-prefix-by-one-pin
                            (pin pins) (common (s260-source-configuration))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-prepared-sampler-reference-token s03-trained-work-edge
                                          acl2::len-of-append len car-cons cdr-cons
                                          (:e bitp) (:e equal) (:e len) (:e <) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
