(in-package "SV")
(include-book "source-opening-activation-handoff"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-before-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-sampler-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-released-opening-copy-clock-has-no-physical-tape-write-and-preserves-the-sampler
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (entry (list 1 0 0 age 0 0 0 0 pos limit))
       (end (s03-embedding-cursor-successor 0 age 0 pos limit))
       (sampler (s03-service-sampler-state prior)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0))
      (and (s03-binary-tape-write-address-p pre)
           (equal (s03-service-sampler-state next) sampler)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
                            (common (s260-source-configuration)) (pc 0) (i 0) (j 0) (k 0) (ell 0))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (common (s260-source-configuration)) (pc 0) (lane 0))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-binary-tape-write-address-p
                                          (:e natp) (:e bitp) (:e unsigned-byte-p) (:e <) (:e equal) car-cons cdr-cons)
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-first-two-clocks-of-a-nontrivial-opening-run-see-the-released-pin-and-cancel-values
  (b* ((common (s260-source-configuration))
       ((mv after-fetch fetch &) (s03-trained-work-edge prior (car pins)))
       ((mv & waiting &) (s03-trained-work-edge after-fetch (cadr pins))))
    (implies (and (consp pins) (consp (cdr pins))
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (caar pins) 1) (equal (s03-head-contact "cancel" fetch) 0)
           (equal (car (cadr pins)) 1) (equal (s03-head-contact "cancel" waiting) 0))))
  :hints (("Goal"
           :use ((:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (common (s260-source-configuration)))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (common (s260-source-configuration)) (pins (cdr pins))
                            (prior (mv-nth 0 (s03-trained-work-edge prior (car pins))))))
           :in-theory (set-difference-theories (union-theories '(s03-trained-work-edge) (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-a-520-clock-window-has-at-least-two-input-pins
  (implies (equal (len pins) 520) (and (consp pins) (consp (cdr pins))))
  :hints (("Goal" :cases ((consp pins) (consp (cdr pins))) :in-theory (enable len) :do-not-induct t))))

(defthm stories260k-fit03-the-opening-run-delivers-the-trained-activations-with-the-tape-write-ports-derived-from-idle-sampling
  (b* ((common (s260-source-configuration))
       (next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 0 0 0 0 0 0 pos limit))
       (end (list 1 0 2 0 0 0 0 0 pos limit))
       ((mv after-fetch fetch &) (s03-trained-work-edge prior (car pins)))
       ((mv & waiting &) (s03-trained-work-edge after-fetch (cadr pins)))
       (sampler (s03-service-sampler-state prior))
       (token (nth pos tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 520)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (bitp (cadr (car pins))) (bitp (cadr (cadr pins)))
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0)
                  (s03-saved-tape-matches-logical-tape-p tape prior) (< pos (len tape)) (unsigned-byte-p 9 token))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (car (s03-saved-scalar-words t next)) token)
           (s03-binary-tape-write-address-p fetch) (s03-binary-tape-write-address-p waiting)
           (s03-embedding-activation-prefix-matches-p 64 next token ram tape))))
  :hints (("Goal"
           :use (s03-a-520-clock-window-has-at-least-two-input-pins
                 s03-the-first-two-clocks-of-a-nontrivial-opening-run-see-the-released-pin-and-cancel-values
                 (:instance s03-a-released-opening-copy-clock-has-no-physical-tape-write-and-preserves-the-sampler
                            (age 0) (pins (car pins)))
                 (:instance s03-a-released-opening-copy-clock-has-no-physical-tape-write-and-preserves-the-sampler
                            (age 1) (pins (cadr pins)) (prior (mv-nth 0 (s03-trained-work-edge prior (car pins)))))
                 stories260k-fit03-the-520-released-opening-clocks-deliver-the-logical-token-and-all-64-trained-activations)
           :in-theory (set-difference-theories
                        (union-theories '(s03-embedding-cursor-successor (:e equal) (:e <) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
