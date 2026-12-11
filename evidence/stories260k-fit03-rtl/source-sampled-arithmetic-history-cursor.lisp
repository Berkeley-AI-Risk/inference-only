(in-package "SV")
(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-arithmetic-frame-and-command-history-advance-the-same-physical-clock
  (b* (((list source edge & sampled & & & cursor) frame)
       ((list next at & ref & & & tx) (s03-sampled-hold-frame-step pin frame))
       ((list source-next edge-next ref-next tx-next)
        (s03-run-active-sampler-command-history (list pin) source edge (acl2::stories260k-fixed-rom) sampled cursor)))
    (implies (natp edge)
      (and (equal next source-next) (equal at edge-next) (equal ref ref-next) (equal tx tx-next))))
  :hints (("Goal"
           :use (s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior (car frame)) (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-run-active-sampler-command-history s03-trained-work-edge
                                        endp car-cons cdr-cons nfix natp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-arithmetic-history-preserves-the-measured-command-history-cursor
  (b* (((list source edge & sampled & & & cursor) frame)
       ((list & & & & & & & tx) (s03-sampled-hold-frame-after-pins pins frame))
       ((list & & & tx-next)
        (s03-run-active-sampler-command-history pins source edge (acl2::stories260k-fixed-rom) sampled cursor)))
    (implies (natp edge)
      (equal tx tx-next)))
  :hints (("Goal"
           :induct (s03-sampled-hold-frame-after-pins pins frame)
           :in-theory (union-theories '(s03-sampled-hold-frame-after-pins (:induction s03-sampled-hold-frame-after-pins)
                                        s03-run-active-sampler-command-history endp car-cons cdr-cons
                                        (:e equal) natp nfix)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-the-arithmetic-frame-and-command-history-advance-the-same-physical-clock (pin (car pins)))
                 (:instance s03-the-first-four-hold-frame-fields-are-the-paired-observer-step (pin (car pins)))))))
