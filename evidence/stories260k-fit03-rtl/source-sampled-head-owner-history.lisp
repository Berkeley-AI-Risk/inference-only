(in-package "SV")
(include-book "source-sampled-head-owner-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-prefix-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-live-pin-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-live-head-cursor-has-its-first-word-busy
  (implies (s03-head-live-cursor-p cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p)))))

(local (defthmd s03-a-head-prefix-with-a-nonempty-tail-needs-more-than-one-clock
  (implies (and (consp pins) (consp (cdr pins)) (<= (len pins) left))
    (and (< 1 left) (<= (len (cdr pins)) (1- left))))
  :hints (("Goal" :expand ((len pins) (len (cdr pins))) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-a-binary-typed-head-list-provides-a-typed-single-head-pin
  (implies (and (consp pins) (acl2::tp-pins-p pins))
    (acl2::tp-pins-p (list (car pins))))
  :hints (("Goal" :in-theory (enable acl2::tp-pins-p) :do-not-induct t))))

(local (defthmd s03-an-empty-observed-history-preserves-the-input-request-owner
  (implies (not (consp pins))
    (equal (car (caddr (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)))
           (car ghost)))
  :hints (("Goal"
           :expand ((s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference))
           :in-theory (union-theories '(endp atom car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-one-released-live-head-pin-with-more-work-keeps-an-idle-sampler-in-the-observer-successor
  (b* (((mv & pre &) (s03-trained-work-edge prior pin))
       ((mv source & &) (s03-observe-sampled-source-edge prior pin edge ghost))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (acl2::tp-pins-p (list pin)) (s03-head-live-cursor-p cursor)
                  (equal (s03-core-saved-fault prior) 0) (s03-head-reset-released-and-not-cancelled-p pre)
                  (equal (car (s03-service-sampler-state prior)) 0) (< 1 (s03-head-clocks-left cursor)))
      (equal (car (s03-service-sampler-state source)) 0)))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-binary-released-head-prefix-keeps-the-physical-tape-and-arms-the-sampler-only-at-the-end
                            (pins (list pin)) (probe 0)))
           :expand ((s03-run-measured-head-score-clocks (list pin) prior (s260-source-configuration))
                    (s03-run-measured-head-score-clocks nil
                      (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))) (s260-source-configuration))
                    (s03-run-measured-head-score-clocks nil
                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))) (s260-source-configuration))
                    (s03-run-measured-head-score-clocks nil
                      (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)) (s260-source-configuration))
                    (s03-service-state-after-pins (list pin) prior (s260-source-configuration))
                    (s03-service-state-after-pins nil
                      (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))) (s260-source-configuration))
                    (s03-service-state-after-pins nil
                      (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)) (s260-source-configuration)))
           :in-theory (union-theories '(s03-trained-work-edge s03-a-live-head-cursor-has-its-first-word-busy
                                        len endp car-cons cdr-cons (:e len) (:e equal) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-every-released-binary-head-prefix-keeps-the-actual-observer-request-owner
  (b* ((common (s260-source-configuration))
       (cursor (s03-head-saved-cursor prior))
       (saved (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)))
    (implies (and (acl2::tp-pins-p pins) (<= (len pins) (s03-head-clocks-left cursor))
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (equal (car (caddr saved)) (car ghost))))
  :hints (("Goal"
           :induct (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)
           :in-theory (set-difference-theories
                        (union-theories '((:induction s03-source-and-reference-state-after-clocks)
                                          s03-a-live-head-cursor-has-its-first-word-busy
                                          s03-an-empty-observed-history-preserves-the-input-request-owner
                                          s03-trained-work-edge s03-head-budget-and-score-count-correct-p
                                          len endp atom car-cons cdr-cons
                                          (:e len) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :expand ((s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)
                    (s03-run-measured-head-score-clocks pins prior (s260-source-configuration))
                    (acl2::tp-pins-p pins))
           :use ((:instance stories260k-fit03-a-released-physical-head-clock-keeps-the-observer-request-owner (pins (car pins)))
                 (:instance s03-one-released-live-head-pin-with-more-work-keeps-an-idle-sampler-in-the-observer-successor
                            (pin (car pins)))
                 s03-a-binary-typed-head-list-provides-a-typed-single-head-pin
                 (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins (car pins)))
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock
                            (pins (car pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior)))
                 (:instance s03-a-head-prefix-with-a-nonempty-tail-needs-more-than-one-clock
                            (left (s03-head-clocks-left (s03-head-saved-cursor prior)))))
           :do-not-induct t)))
