(in-package "SV")

(include-book "source-cached-step-arithmetic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-clear-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/rev" :dir :system))

; A cached plan still ends in the full trained output head.

(defthmd s260-the-full-cached-plan-has-a-nine-bit-reference-winner
  (b* ((rom (s260-trained-tensors))
       (plan (acl2::tp-plan start n))
       (ans (acl2::tp-read '(:winner) (acl2::tp-run-plan plan ram rom tape) nil nil)))
    (implies (and (natp n) (natp start)) (unsigned-byte-p 9 ans)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance acl2::s14-token-prefix-is-the-real-plan-before-its-final-head (acl2::pos start) (acl2::n n))
                 (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
                   (acl2::p (acl2::s14-token-prefix-plan n start)) (acl2::q (acl2::tp-head (+ -1 start n)))
                   (acl2::rom (s260-trained-tensors)) (acl2::ram ram) (acl2::tape tape))
                 (:instance acl2::s14-real-trained-head-publishes-the-first-index-attaining-the-maximum-over-all-512-logits
                   (acl2::pos (+ -1 start n)) (acl2::tape tape) (acl2::q 0)
                   (acl2::ram (acl2::tp-run-plan (acl2::s14-token-prefix-plan n start) ram (s260-trained-tensors) tape))))
           :in-theory (union-theories '(s260-trained-tensors-are-the-original-trained-rom
                                        acl2::tp-read (:e integerp) (:e binary-+) natp
                                        (:e equal) (:e car) (:e last) (:e butlast))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-planned-cached-step-winner-is-nine-bits-at-launch
  (implies (s260-cached-step-origin-p history launched running origin)
           (unsigned-byte-p 9 (acl2::tp-read '(:winner) (acl2::m5d-final-ram (s260-trained-tensors) running) nil nil)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-validated-engine-has-a-plan (s running) (rom (s260-trained-tensors)))
                 (:instance s260-the-planned-result-at-index-zero-is-the-full-plan
                   (s running) (rom (s260-trained-tensors)))
                 (:instance s260-the-full-cached-plan-has-a-nine-bit-reference-winner
                   (n (- (len (acl2::tp-get :tape running)) (nfix (acl2::tp-get :cached running))))
                   (start (nfix (acl2::tp-get :cached running)))
                   (ram (acl2::tp-get :ram running)) (tape (acl2::tp-get :tape running))))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-cached-ready-slot-entry
                                        s260-ready-slot-entry s260-core-matches-running-model
                                        (:type-prescription nfix) natp posp nfix (:e equal))
                                      (theory 'minimal-theory)))))

; The matched receiver and parser determine CLEAR on each released input.

(defund s260-cached-uart-entry-p (launched running)
  (let ((fixed (s260-source-configuration)))
    (and (s260-winning-scalar-agrees-at-finishing-site launched fixed running)
         (s260-saved-table-byte-counters-p launched fixed)
         (s260-matched-serial-state launched fixed running nil))))

(defthmd s260-cached-step-running-uart-contacts-agree-throughout
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-uninterrupted-running-input-p segment launched fixed origin rom running))
             (and (natp origin)
                  (s260-matched-serial-state launched fixed running nil)
                  (s260-running-core-history-p segment launched fixed origin rom running))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-the-planned-cached-step-winner-is-nine-bits-at-launch
                 stories260k-rtl-a-cached-step-retires-every-reference-result-and-matches-commit-timing
                 (:instance s260-correct-running-history-establishes-all-physical-uart-contacts
                   (pins segment) (prior launched) (edge origin) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration)) (s running) (g nil)))
           :in-theory (union-theories '(s260-cached-uart-entry-p s260-matching-running-prefix-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-live-cached-step-prefix-determines-its-next-clear-bit
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix launched fixed))
       (s (s260-reference-after-pins prefix origin rom running))
       (pre (mv-nth 1 (s260-service-rise prior (list 1 next-rx) fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-uninterrupted-running-input-p prefix launched fixed origin rom running)
                  (consp (acl2::tp-get :plan s)) (bitp next-rx))
             (equal (s260-pin "clear" pre) (if (s260-reference-cancel-p s) 1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance stories260k-rtl-a-cached-step-retires-every-reference-result-and-matches-commit-timing (segment prefix))
                 (:instance s260-cached-step-running-uart-contacts-agree-throughout (segment prefix))
                 (:instance stories260k-rtl-running-uart-history-needs-only-the-core-completion-and-winner-interface
                   (pins prefix) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running) (g nil) (owner nil))
                 (:instance s260-compute-segments-join-at-a-live-reference-boundary
                   (a prefix) (b nil) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-matched-serial-state-determines-the-next-clear-pin
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins prefix launched (s260-source-configuration) origin (s260-trained-tensors) running nil))
                   (rx next-rx) (fixed (s260-source-configuration))))
           :expand ((:free (q f) (s260-compute-segment-p nil q f)))
           :in-theory (union-theories '(s260-matching-running-prefix-p s260-core-matches-running-model
                                        (:e endp) (:e atom) (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-step-extends-a-clear-free-prefix-on-the-next-reference-pin
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (whole (append prefix (list p))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (s260-reference-running-input-p whole origin rom running)
                  (s260-released-before-clear-p prefix launched fixed))
             (s260-released-before-clear-p whole launched fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a prefix) (b (list p)) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-last-reference-running-pin-is-released-and-does-not-cancel
                   (edge (+ origin (len prefix))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) running)))
                 (:instance s260-a-live-cached-step-prefix-determines-its-next-clear-bit (next-rx (cadr p))))
           :expand ((:free (q fixed) (s260-released-before-clear-p (list p) q fixed))
                    (:free (q fixed) (s260-released-before-clear-p nil q fixed)))
           :in-theory (union-theories '(s260-reference-running-input-p s260-uninterrupted-running-input-p
                   s260-physical-clear-free-prefix-and-suffix-compose (:e consp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Induct on prefixes ending at successive edges of the same run.

(defthmd s260-cached-prefixes-with-reference-running-inputs-have-clear-low-reverse
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (pins (acl2::rev back)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p pins origin rom running))
             (s260-released-before-clear-p pins launched fixed)))
  :hints (("Goal" :induct (len back) :in-theory (union-theories '(len endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/1" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-cached-step-extends-a-clear-free-prefix-on-the-next-reference-pin
                   (prefix (acl2::rev (cdr back))) (p (car back)))
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a (acl2::rev (cdr back))) (b (list (car back)))
                   (edge origin) (rom (s260-trained-tensors)) (s running)))
           :expand ((acl2::rev back))
           :in-theory (union-theories '((:type-prescription acl2::rev) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :expand ((acl2::rev back) (:free (q f) (s260-released-before-clear-p nil q f)))
           :in-theory (union-theories '(endp atom (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-cached-step-needs-only-reference-running-inputs
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p pins origin rom running))
             (s260-uninterrupted-running-input-p pins launched fixed origin rom running)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cached-prefixes-with-reference-running-inputs-have-clear-low-reverse
                   (back (acl2::rev pins))) s260-reference-pin-lists-are-proper)
           :in-theory (union-theories '(s260-reference-running-input-p s260-uninterrupted-running-input-p
                                       acl2::rev-of-rev acl2::list-fix-when-true-listp)
                                      (theory 'minimal-theory)))))

; Derive both the UART trace and the retirement schedule from the pin history.

(defthm stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (records (s260-observed-trace segment launched fixed origin owner))
       (ghost (s260-compute-ghost-after-pins segment launched fixed origin rom running nil))
       (pre (mv-nth 1 (s260-service-rise after (list 1 next-rx) fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running))
             (and (s260-released-before-clear-p segment launched fixed)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (equal (s260-core-done-bits segment launched fixed)
                         (s260-model-commit-bits segment origin rom running))
                  (equal (s260-record-tx-pins records)
                         (s260-reference-tx-pins segment origin rom running))
                  (s260-matched-serial-state after fixed ref ghost)
                  (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise after '(1 1) fixed)))
                  (implies (and (consp (acl2::tp-get :plan ref)) (bitp next-rx))
                           (equal (s260-pin "clear" pre) (if (s260-reference-cancel-p ref) 1 0))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cached-step-needs-only-reference-running-inputs (pins segment))
                 stories260k-rtl-a-cached-step-retires-every-reference-result-and-matches-commit-timing
                 s260-cached-step-running-uart-contacts-agree-throughout
                 (:instance s260-a-live-cached-step-prefix-determines-its-next-clear-bit (prefix segment))
                 (:instance stories260k-rtl-running-uart-history-needs-only-the-core-completion-and-winner-interface
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running) (g nil)))
           :in-theory (union-theories '(s260-uninterrupted-running-input-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
