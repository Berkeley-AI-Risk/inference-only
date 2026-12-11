(in-package "SV")
(include-book "source-layer-normalization-lane-range"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-reference-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-complete-reference-rms-plan-follows-setup-with-the-gain-block
  (let* ((plan (acl2::tp-rms gain :x 64 ell pos))
         (block (cadddr plan)))
    (equal (acl2::tp-run-plan plan ram rom tape)
           (acl2::tp-run-block (acl2::tp-count block) block
             (acl2::tp-run-plan (take 3 plan) ram rom tape) rom tape)))
  :hints (("Goal"
           :in-theory (e/d (acl2::tp-rms acl2::tp-block acl2::tp-run-plan)
                           (acl2::tp-run-block acl2::tp-count acl2::s14-reference-span-is-the-m1-block-suffix))
           :do-not-induct t))))

(defthm stories260k-fit03-the-complete-released-layer-rms-window-computes-all-64-words-of-the-reference-rms-plan
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (+ pc 8) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (gain (s03-layer-rms-gain-bank (+ pc 4)))
       (plan (acl2::tp-rms gain :x 64 ell pos))
       (model (acl2::tp-run-plan plan ram rom tape)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 10384)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (unsigned-byte-p 6 probe))
      (and (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) (acl2::tp-read '(:den) model rom tape))
           (s03-final-normalization-activation-bank-matches-p next ram rom tape)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next))
           (equal (s03-physical-final-normalization-word probe next)
                  (loghead 16 (acl2::tp-read (list :n probe) model rom tape))))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 656) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-released-layer-rms-prefix-reaches-reference-gain-entry-with-the-original-idle-divider
                            (pins (take 656 pins)) (common (s260-source-configuration))
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-reference-layer-rms-setup-computes-a-positive-signed-denominator-and-preserves-each-input
                            (saved prior) (rom (acl2::stories260k-fixed-rom)) (lane probe)
                            (gain (s03-layer-rms-gain-bank (+ pc 4))))
                 (:instance s03-agreement-with-reference-layer-activations-survives-the-reference-rms-setup
                            (saved (s03-service-state-after-pins (take 656 pins) prior (s260-source-configuration)))
                            (rom (acl2::stories260k-fixed-rom)) (gain (s03-layer-rms-gain-bank (+ pc 4))))
                 (:instance stories260k-fit03-the-64-layer-gain-rows-agree-with-the-exact-reference-gain-block
                            (pc (+ pc 4)) (pins (nthcdr 656 pins))
                            (prior (s03-service-state-after-pins (take 656 pins) prior (s260-source-configuration)))
                            (ram (acl2::tp-run-plan (take 3 (acl2::tp-rms (s03-layer-rms-gain-bank (+ pc 4)) :x 64 ell pos))
                                                   ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-the-complete-reference-rms-plan-follows-setup-with-the-gain-block
                            (rom (acl2::stories260k-fixed-rom)) (gain (s03-layer-rms-gain-bank (+ pc 4))))
                 (:instance s03-agreement-after-the-reference-rms-setup-still-uses-the-original-reference-activations
                            (saved (s03-service-state-after-pins pins prior (s260-source-configuration)))
                            (rom (acl2::stories260k-fixed-rom)) (gain (s03-layer-rms-gain-bank (+ pc 4)))))
           :cases ((equal pc 2))
           :in-theory (union-theories '(member-equal (:e natp) (:e <) (:e equal) (:e binary-+)
                                        (:e unary--) acl2::s03-final-normalization-reference-denominator)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
