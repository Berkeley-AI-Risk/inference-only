(in-package "SV")

(include-book "source-first-step-clear-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-commit-tape" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-reply" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-reset-recovery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd s260-clear-makes-the-observed-service-done-low
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (bitp rx) (equal (s260-pin "clear" pre) 1))
             (equal (s260-pin "done" pre) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-clear-suppresses-every-model-and-tape-enable-and-stops-both-iterative-engines
                 (:instance s260-disabled-work-port (path "done") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-bit-pins-are-four-state (:e s260-cancel-port-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-progress-domain-starts-with-busy
  (implies (s14-progress-domain cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (union-theories '(s14-progress-domain eql) (theory 'minimal-theory)))))

(defthmd s260-six-legal-control-fields-permit-a-clear-sample
  (implies (and (equal fields (list 1 rx 0 1 0 size)) (bitp rx) (unsigned-byte-p 8 size))
           (s260-front-control-permitted fields))
  :hints (("Goal" :in-theory (union-theories '(s260-front-control-permitted s14-control-samplep
                    s260-bit-is-unsigned-one nth (:e zp) (:e binary-+) (:e eql) (:e bitp)
                    car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-clear-on-a-live-core-supplies-a-permitted-control-sample
  (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
    (implies (and (bitp rx) (s14-progress-domain (s260-saved-cursor prior fixed))
                  (unsigned-byte-p 8 (s260-pin "length" pre)) (equal (s260-pin "clear" pre) 1))
             (s260-front-control-permitted (s260-front-input pre))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-clear-makes-the-observed-service-done-low s260-clear-restores-launch-state
                 s260-released-edge-samples-the-saved-busy-and-sending-bits
                 (:instance s260-progress-domain-starts-with-busy (cursor (s260-saved-cursor prior fixed)))
                 (:instance s260-front-control-indices (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-actual-front-external-inputs (pins (list 1 rx)))
                 (:instance s260-byte-parser-fields-as-pins (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-six-legal-control-fields-permit-a-clear-sample
                   (fields (s260-front-input (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                   (size (s260-pin "length" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '(s260-same-command-contact s260-same-service-state s260-bit-pins-are-four-state
                     (:e s260-original-name-p) (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Use the running core relation, the unchanged tape and the serial invariant on the same prefix.
(defthmd s260-first-live-prefix-has-the-measured-state-needed-to-recover
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (g (s260-compute-ghost-after-pins segment launched fixed origin rom running nil))
       (pre (mv-nth 1 (s260-service-rise after (list 1 next-rx) fixed))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-reference-running-input-p segment origin rom running)
                  (consp (acl2::tp-get :plan ref)) (bitp next-rx) (s260-reference-cancel-p ref))
             (and (natp origin) (s260-matched-serial-state after fixed ref g)
                  (s14-progress-domain (s260-saved-cursor after fixed))
                  (s14-clear-frame-p (s260-nonrunning-frame ref))
                  (unsigned-byte-p 8 (s260-pin "length" pre)) (equal (s260-pin "clear" pre) 1))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-first-run-needs-only-reference-running-inputs (pins segment))
                 s260-first-run-matches-without-assumed-retirements s260-first-step-running-uart-contacts-agree-throughout
                 s260-first-running-prefix-derives-physical-clear-and-the-next-decode
                 s260-the-first-step-counts-match-without-assumed-computation
                 s260-the-first-accepted-step-starts-with-the-reference-counts
                 (:instance stories260k-rtl-running-uart-history-needs-only-the-core-completion-and-winner-interface
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running) (g nil) (owner nil))
                 (:instance s260-compute-segments-join-at-a-live-reference-boundary
                   (a segment) (b nil) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-nonterminal-compute-prefix-keeps-the-reference-tape
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-reference-counts-appear-on-the-physical-preclock-pins
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))) (rx next-rx)
                   (fixed (s260-source-configuration)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-reached-length-is-eight-bits (tape (acl2::tp-get :tape running)))
                 (:instance s260-reference-cancel-means-the-parser-issued-clear
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :expand ((:free (q f) (s260-compute-segment-p nil q f)))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p s260-core-matches-running-model
                         s260-reference-counts-fit-to-run s260-same-command-contact (:e s260-original-name-p)
                         (:e endp) (:e atom) (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-first-run-clear-and-its-subsequent-command-traffic-have-the-v2-trace
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment))) (p (list 1 next-rx)) (seq (cons p suffix))
       (reset-ref (mv-nth 0 (acl2::tp-cycle p edge rom ref))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-reference-running-input-p segment origin rom running)
                  (consp (acl2::tp-get :plan ref)) (bitp next-rx) (s260-reference-cancel-p ref)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix (1+ edge) rom reset-ref))
             (acl2::tp-v2-matches seq (s260-observed-trace seq after fixed edge ghost) edge rom ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-live-prefix-has-the-measured-state-needed-to-recover
                 (:instance s260-clear-on-a-live-core-supplies-a-permitted-control-sample
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx next-rx) (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-clear-aborts-any-step-and-resumes-the-v2-command-protocol
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (g (s260-compute-ghost-after-pins segment launched (s260-source-configuration) origin (s260-trained-tensors) running nil))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (rx next-rx) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ origin (len segment)))))
           :in-theory (union-theories '(natp (:type-prescription len)) (theory 'minimal-theory)))))

(defthmd s260-dropping-a-complete-record-prefix
  (equal (nthcdr (len rows) (append rows suffix)) suffix)
  :hints (("Goal" :induct (len rows) :in-theory (enable nthcdr acl2::nthcdr-of-cons))))

(defthmd s260-reset-record-and-an-arbitrary-prefix-can-be-dropped
  (implies (equal (len rows) count)
           (equal (nthcdr (1+ count) (cons reset (append rows suffix))) suffix))
  :hints (("Goal" :do-not '(preprocess) :use (s260-dropping-a-complete-record-prefix)
           :in-theory (enable acl2::nthcdr-of-cons))))

(defthmd s260-records-after-any-prefix-of-the-physical-history
  (b* ((prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins prefix prior fixed)) (g (s260-observer-after-pins prefix prior fixed 1 nil))
       (edge (1+ (len prefix))))
    (equal (nthcdr edge (s260-observed-from-reset (append prefix suffix) powerup))
           (s260-observed-trace suffix after fixed edge g)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-physical-trace-append (a prefix) (b suffix) (prior (s260-post-reset-state powerup))
                   (fixed (s260-source-configuration)) (edge 1) (ghost nil)))
           :in-theory (union-theories '(s260-trace-after-compulsory-reset s260-observed-trace-length
                    s260-reset-record-and-an-arbitrary-prefix-can-be-dropped (:e natp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-clear-interrupting-the-first-step-recovers-the-v2-trace-through-the-next-command-prefix
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (p (list 1 rx)) (owner (1+ (len history))) (origin (1+ owner))
       ((mv running & &) (acl2::tp-cycle p owner rom before))
       (ref (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment))) (clear-pin (list 1 next-rx))
       (cleared (mv-nth 0 (acl2::tp-cycle clear-pin edge rom ref)))
       (seq (cons clear-pin suffix)) (prefix (append history (cons p segment)))
       (records (s260-observed-from-reset (append prefix seq) powerup)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (s260-reference-running-input-p segment origin rom running)
                  (consp (acl2::tp-get :plan ref)) (bitp next-rx) (s260-reference-cancel-p ref)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix (1+ edge) rom cleared))
             (acl2::tp-v2-matches seq (nthcdr edge records) edge rom ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-records-after-any-prefix-of-the-physical-history
                   (prefix (append history (cons (list 1 rx) segment))) (suffix (cons (list 1 next-rx) suffix)))
                 (:instance s260-first-run-clear-and-its-subsequent-command-traffic-have-the-v2-trace
                   (launched (mv-nth 0 (s260-instrumented-rise
                                        (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                        (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))
                   (ghost (s260-observer-after-pins (append history (cons (list 1 rx) segment))
                             (s260-post-reset-state powerup) (s260-source-configuration) 1 nil))))
           :expand ((:free (q f) (s260-state-after-pins (cons (list 1 rx) segment) q f))
                    (len (cons (list 1 rx) segment)))
           :in-theory (union-theories '(s260-first-run-origin-p s260-exp-state-after-pins-appends
                          acl2::len-of-append associativity-of-+ commutativity-of-+ acl2::commutativity-2-of-+
                          (:e binary-+) endp atom car-cons cdr-cons) (theory 'minimal-theory))))
  :rule-classes nil)
