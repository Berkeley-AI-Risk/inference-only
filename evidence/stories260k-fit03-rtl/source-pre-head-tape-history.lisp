(in-package "SV")
(include-book "source-pre-head-sampler-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-before-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-first-active-released-pre-head-pin-is-an-active-released-singleton
  (implies (and (consp pins)
                (s03-before-head-each-core-clock-is-busy-p pins prior common)
                (s03-released-uncancelled-core-pin-prefix-p pins prior common))
    (and (s03-before-head-each-core-clock-is-busy-p (list (car pins)) prior common)
         (s03-released-uncancelled-core-pin-prefix-p (list (car pins)) prior common)
         (equal (s03-service-state-after-pins (list (car pins)) prior common)
                (mv-nth 0 (s03-configured-source-edge prior (car pins) common)))))
  :hints (("Goal"
           :expand ((s03-before-head-each-core-clock-is-busy-p pins prior common)
                    (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                    (s03-before-head-each-core-clock-is-busy-p (list (car pins)) prior common)
                    (s03-released-uncancelled-core-pin-prefix-p (list (car pins)) prior common)
                    (s03-service-state-after-pins (list (car pins)) prior common)
                    (:free (state) (s03-before-head-each-core-clock-is-busy-p nil state common))
                    (:free (state) (s03-released-uncancelled-core-pin-prefix-p nil state common))
                    (:free (state) (s03-service-state-after-pins nil state common)))
           :in-theory (union-theories '(endp car-cons cdr-cons (:e consp)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-active-pre-head-clocks-have-the-busy-bit-asserted-in-the-physical-cursor
  (let ((cursor (s03-pre-head-saved-cursor prior)))
    (implies (s14-progress-domain cursor)
      (equal (car cursor) 1)))
  :hints (("Goal"
           :use (s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths (cursor (s03-pre-head-saved-cursor prior))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-a-binary-released-pre-head-history-preserves-each-physical-word-of-the-precommit-tape
  (b* ((common (s260-source-configuration))
       (after (s03-service-state-after-pins pins prior common))
       (sampler (s03-service-sampler-state prior)))
    (implies (and (acl2::tp-pins-p pins) (unsigned-byte-p 11 probe)
                  (s03-before-head-each-core-clock-is-busy-p pins prior common)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0))
      (equal (s260-physical-tape-word probe (s03-saved-physical-tape-array after))
             (s260-physical-tape-word probe (s03-saved-physical-tape-array prior)))))
  :hints (("Goal" :induct (s03-before-head-each-core-clock-is-busy-p pins prior (s260-source-configuration))
           :in-theory (union-theories '(s03-before-head-each-core-clock-is-busy-p s03-service-state-after-pins
                                        acl2::tp-pins-p endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-the-first-active-released-pre-head-pin-is-an-active-released-singleton
                            (common (s260-source-configuration)))
                 s03-active-pre-head-clocks-have-the-busy-bit-asserted-in-the-physical-cursor
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (common (s260-source-configuration)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins (car pins)))
                 (:instance stories260k-fit03-any-released-uncancelled-history-of-active-pre-head-clocks-preserves-the-idle-sampler-and-seed
                            (common (s260-source-configuration)) (pins (list (car pins))))
                 (:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                            (common (s260-source-configuration)) (pins (car pins)))
                 (:instance stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls
                            (pins (car pins))))
           :in-theory (union-theories '(acl2::tp-pins-p s03-before-head-each-core-clock-is-busy-p
                                        s03-trained-work-edge endp car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-every-word-of-a-tape-of-at-most-128-tokens-fits-the-physical-address
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 128))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-a-binary-released-pre-head-history-keeps-the-logical-tape-in-the-physical-tape-ram
  (b* ((common (s260-source-configuration))
       (after (s03-service-state-after-pins pins prior common))
       (sampler (s03-service-sampler-state prior)))
    (implies (and (acl2::tp-pins-p pins) (<= (len tape) 128)
                  (s03-before-head-each-core-clock-is-busy-p pins prior common)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0)
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (s03-saved-tape-matches-logical-tape-p tape after)))
  :hints (("Goal"
           :expand ((s03-saved-tape-matches-logical-tape-p tape
                      (s03-service-state-after-pins pins prior (s260-source-configuration))))
           :use ((:instance s03-every-word-of-a-tape-of-at-most-128-tokens-fits-the-physical-address
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration)))))
                 (:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration)))))
                 (:instance stories260k-fit03-a-binary-released-pre-head-history-preserves-each-physical-word-of-the-precommit-tape
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
