(in-package "SV")
(include-book "source-head-sampler-phase"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-before-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-head-and-work-progress-read-the-same-saved-busy-bit
  (equal (car (s03-head-saved-cursor prior)) (car (s03-pre-head-saved-cursor prior)))
  :hints (("Goal" :in-theory (union-theories '(s03-head-saved-cursor s03-pre-head-saved-cursor
                                             (:e s03-work-low-equations) svexlist-eval-of-cons car-cons)
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-head-row-is-the-fourth-cursor-word
  (equal (nth 3 cursor) (cadddr cursor))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-live-head-state-has-a-physical-busy-bit-and-a-nine-bit-score-row
  (let ((cursor (s03-head-saved-cursor prior)))
    (implies (s03-head-live-cursor-p cursor)
      (and (equal (car cursor) 1) (equal (car (s03-pre-head-saved-cursor prior)) 1)
           (unsigned-byte-p 9 (nth 3 cursor)))))
  :hints (("Goal" :use s03-head-and-work-progress-read-the-same-saved-busy-bit
           :in-theory (enable s03-head-live-cursor-p s03-the-head-row-is-the-fourth-cursor-word)))))

(local (defthmd s03-the-measured-score-input-row-is-the-nine-bit-cursor-row
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (input (s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 (s03-source-edge env)))))
    (implies (and (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                  (equal (s03-core-saved-fault prior) 0) (s03-head-reset-released-and-not-cancelled-p pre))
      (unsigned-byte-p 9 (cadr (cddddr input)))))
  :hints (("Goal"
           :use (s03-the-live-head-state-has-a-physical-busy-bit-and-a-nine-bit-score-row
                 stories260k-fit03-a-released-live-head-edge-defines-the-physical-score-strobe-and-row
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (env (s03-source-edge-environment prior pins common))
                            (paths *s03-observed-score-index-paths*)))
           :in-theory (union-theories '(s03-measured-paths (:e s03-known-measured-paths-p)
                                        (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-one-configured-head-clock-uses-the-measured-sampler-contacts
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common)))
    (equal (s03-service-sampler-state next)
           (s03-sampler-local-clock (s03-service-sampler-state prior)
              (s03-measured-paths *s03-sampler-service-paths* pre) acl2::*s03-packed-sampling-image*)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
                            (pins (list pins))))
           :in-theory (union-theories '(s03-sampler-contact-history s03-sampler-saved-state-history
                                        s03-sampler-local-state-history endp atom car-cons cdr-cons
                                        cons-equal (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-preterminal-configured-head-edge-preserves-the-idle-sampler-phase
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (s03-head-saved-cursor prior))
       ((mv next & &) (s03-configured-source-edge prior pins common))
       (sampler (s03-service-sampler-state prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre)
                  (equal (car sampler) 0) (< 1 (s03-head-clocks-left cursor)))
      (equal (car (s03-service-sampler-state next)) 0)))
  :hints (("Goal"
           :use (s03-one-configured-head-clock-uses-the-measured-sampler-contacts
                 s03-a-released-head-edge-supplies-binary-score-controls-and-the-last-row-strobe
                 s03-the-measured-score-input-row-is-the-nine-bit-cursor-row
                 (:instance s03-a-released-sampler-capture-edge-remains-idle-before-the-final-score
                            (saved (s03-service-sampler-state prior))
                            (input (s03-measured-paths *s03-sampler-service-paths*
                                      (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common)))))
                            (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-configured-source-edge (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-each-live-head-edge-with-an-idle-sampler-holds-the-physical-tape
  (b* ((common (s260-source-configuration))
       ((mv next & &) (s03-configured-source-edge prior pins common)))
    (implies (and (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe))
      (equal (s260-physical-tape-word probe (s03-saved-physical-tape-array next))
             (s260-physical-tape-word probe (s03-saved-physical-tape-array prior)))))
  :hints (("Goal"
           :use (s03-the-live-head-state-has-a-physical-busy-bit-and-a-nine-bit-score-row
                 (:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                            (common (s260-source-configuration)))
                 stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls)
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-every-binary-released-head-prefix-keeps-the-physical-tape-and-arms-the-sampler-only-at-the-end
  (b* ((common (s260-source-configuration))
       ((mv & & released) (s03-run-measured-head-score-clocks pins prior common))
       (cursor (s03-head-saved-cursor prior))
       (after (s03-service-state-after-pins pins prior common)))
    (implies (and (acl2::tp-pins-p pins) (s03-head-live-cursor-p cursor)
                  (equal (s03-core-saved-fault prior) 0) released
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (unsigned-byte-p 11 probe) (<= (len pins) (s03-head-clocks-left cursor)))
      (and (equal (s260-physical-tape-word probe (s03-saved-physical-tape-array after))
                  (s260-physical-tape-word probe (s03-saved-physical-tape-array prior)))
           (implies (< (len pins) (s03-head-clocks-left cursor))
             (equal (car (s03-service-sampler-state after)) 0)))))
  :hints (("Goal"
           :induct (s03-run-measured-head-score-clocks pins prior (s260-source-configuration))
           :in-theory (e/d (s03-service-state-after-pins acl2::tp-pins-p)
                            (s03-source-edge-environment s03-work-edge s03-configured-source-edge
                             s03-head-score-clock s03-head-saved-cursor s03-head-live-cursor-p
                             s03-head-clocks-left s03-core-saved-fault s03-service-sampler-state
                             s03-saved-physical-tape-array s260-physical-tape-word
                             s03-head-reset-released-and-not-cancelled-p mv-nth)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :use (s03-the-live-head-state-has-a-physical-busy-bit-and-a-nine-bit-score-row
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock
                            (common (s260-source-configuration)) (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior)))
                 (:instance s03-a-preterminal-configured-head-edge-preserves-the-idle-sampler-phase
                            (common (s260-source-configuration)) (pins (car pins)))
                 (:instance s03-each-live-head-edge-with-an-idle-sampler-holds-the-physical-tape (pins (car pins)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins (car pins))))
           :in-theory (e/d (s03-head-budget-and-score-count-correct-p len)
                            (s03-source-edge-environment s03-work-edge s03-configured-source-edge
                             s03-head-score-clock s03-head-saved-cursor s03-head-live-cursor-p
                             s03-head-clocks-left s03-core-saved-fault s03-service-sampler-state
                             s03-saved-physical-tape-array s260-physical-tape-word
                             s03-head-reset-released-and-not-cancelled-p mv-nth)))
          ("Subgoal *1/1" :use s03-the-live-head-state-has-a-physical-busy-bit-and-a-nine-bit-score-row))
  :rule-classes nil)

(local (defthmd s03-an-occupied-tape-address-fits-its-eleven-bit-physical-port
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 128))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-every-binary-released-head-prefix-preserves-agreement-with-the-logical-tape
  (b* ((common (s260-source-configuration))
       (after (s03-service-state-after-pins pins prior common))
       ((mv & & released) (s03-run-measured-head-score-clocks pins prior common))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (acl2::tp-pins-p pins) (s03-head-live-cursor-p cursor)
                  (equal (s03-core-saved-fault prior) 0) released
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (<= (len pins) (s03-head-clocks-left cursor)) (<= (len tape) 128)
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (s03-saved-tape-matches-logical-tape-p tape after)))
  :hints (("Goal"
           :expand ((s03-saved-tape-matches-logical-tape-p tape
                     (s03-service-state-after-pins pins prior (s260-source-configuration))))
           :use ((:instance s03-an-occupied-tape-address-fits-its-eleven-bit-physical-port
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration)))))
                 (:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration)))))
                 (:instance stories260k-fit03-every-binary-released-head-prefix-keeps-the-physical-tape-and-arms-the-sampler-only-at-the-end
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (s03-service-state-after-pins pins prior (s260-source-configuration))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
