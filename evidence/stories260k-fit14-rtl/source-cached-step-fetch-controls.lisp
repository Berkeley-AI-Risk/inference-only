(in-package "SV")

(include-book "source-cached-step-interior-records" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-fetch-observer-order" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; An aligned compute slot classifies every clock by its reference age.

(defthmd s260-every-aligned-compute-clock-is-fetch-issue-interior-or-retirement
  (b* ((age (acl2::tp-get :age s))
       (op (car (acl2::m5d-inflight rom s)))
       (final-age (1- (acl2::tp-slot op))))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (or (equal age 0) (equal age 1) (equal age 2)
                 (s260-quiet-running-slot-clock-p age op)
                 (equal age final-age))))
  :hints (("Goal" :in-theory (union-theories '(s260-core-matches-running-model acl2::m5d-engine-valid
                                              s260-quiet-running-slot-clock-p s260-quiet-running-clock-age-p
                                              acl2::tp-slot member-equal natp nfix
                                              (:e equal) (:e <) (:e binary-+) (:e integerp))
                                            (theory 'minimal-theory)))))

; At either fetch age the source emits only reads and holds TX high.

(defthmd s260-a-cached-fetch-clock-has-only-read-effects
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv & pre post) (s260-instrumented-rise ending p fixed))
       ((mv next effects commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (member-equal (acl2::tp-get :age model) '(0 1)))
             (and (equal (s260-pin "rst_n" pre) 1)
                  (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0)
                  (equal (s260-pin "uart_tx" post) 1)
                  (not (s260-issued-computation pre post))
                  (not (s260-tape-row t pre post))
                  (not (s260-source-access-rows t pre post))
                  (not commit)
                  (not (acl2::tp-get :tx next))
                  (equal effects
                         (s260-transaction-effects (acl2::m5d-inflight rom model)
                                                   (acl2::tp-get :age model)
                                                   (acl2::tp-get :owner model))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-observer-control-fields-stay-cropped-after-any-launch
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-both-cached-engine-busy-bits-are-binary-before-the-next-compute-clock
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-cached-clock-with-idle-reference-has-idle-tx
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-aligned-fetch-has-no-nonread-effects-in-either-machine
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (theory 'minimal-theory))))
