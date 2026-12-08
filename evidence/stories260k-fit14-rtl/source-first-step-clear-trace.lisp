(in-package "SV")

(include-book "source-first-step-uart" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/rev" :dir :system))

; Decode CLEAR from the registered receiver and parser, for any core status.

(defthmd s260-clear-decode-only-requires-reset-sending-and-a-valid-parser
  (b* ((frame (s260-command-frame (s14-front-view front) i)))
    (implies (and (s14-frontp front) (bitp (nth 0 i)) (bitp (nth 2 i)))
             (equal (car (s14-clear-step front i)) (if (s14-clear-frame-p frame) 1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s14-clear-frame-control
                  (idx (nth 0 (cadr front))) (op (nth 1 (cadr front)))
                  (low (nth 2 (cadr front))) (high (nth 3 (cadr front))) (checksum (nth 4 (cadr front)))
                  (valid (nth 6 (car front))) (byte (nth 7 (car front)))
                  (rst (nth 0 i)) (sending (nth 2 i)) (busy (nth 3 i)) (done (nth 4 i)) (length (nth 5 i))))
           :in-theory (union-theories '(s260-command-frame-from-registered-parser s260-parser-frame
                      s14-clear-step s14-front-env s14-frontp s14-parserp s14-rxp s14-rx-widths
                      s260-bit-is-unsigned-one return-last car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-matched-serial-state-determines-the-next-clear-pin
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed))))
    (implies (and (bitp rx) (s260-matched-serial-state prior fixed s g) (not (acl2::tp-get :tx s)))
             (equal (s260-pin "clear" pre) (if (s260-reference-cancel-p s) 1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-actual-front-step (pins (list 1 rx)))
                 (:instance s260-carry-front (pins (list 1 rx)))
                 (:instance s260-actual-front-external-inputs (pins (list 1 rx)))
                 s260-matched-transmitter-gives-sending-bit
                 (:instance s260-clear-decode-only-requires-reset-sending-and-a-valid-parser
                   (front (s260-saved-front prior fixed))
                   (i (s260-front-input (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
                 (:instance s260-running-parser-projection
                   (i (s260-front-input (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
                 s260-reference-cancel-means-the-parser-issued-clear)
           :in-theory (union-theories '(s260-matched-serial-state (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Extend a running prefix by one released input using the reference packet decoder.

(defthmd s260-a-live-first-step-prefix-determines-its-next-clear-bit
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix launched fixed))
       (s (s260-reference-after-pins prefix origin rom running))
       (pre (mv-nth 1 (s260-service-rise prior (list 1 next-rx) fixed))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-uninterrupted-running-input-p prefix launched fixed origin rom running)
                  (consp (acl2::tp-get :plan s)) (bitp next-rx))
             (equal (s260-pin "clear" pre) (if (s260-reference-cancel-p s) 1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-first-run-matches-without-assumed-retirements (segment prefix))
                 (:instance s260-first-step-running-uart-contacts-agree-throughout (segment prefix))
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
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p s260-core-matches-running-model
                                       (:e endp) (:e atom) (:e consp))
                                      (theory 'minimal-theory)))))

(defund s260-reference-running-input-p (pins edge rom s)
  (and (acl2::tp-pins-p pins) (s260-released-inputs-p pins)
       (s260-model-without-cancel pins edge rom s)
       (s260-reference-run-active-before-each-pin-p pins edge rom s)))

(defthmd s260-released-inputs-split-at-any-prefix
  (equal (s260-released-inputs-p (append a b))
         (and (s260-released-inputs-p a) (s260-released-inputs-p b)))
  :hints (("Goal" :induct (len a) :in-theory (enable s260-released-inputs-p))))

(defthmd s260-reference-running-input-splits-into-prefix-and-suffix
  (implies (and (natp edge) (true-listp a)
                (s260-reference-running-input-p (append a b) edge rom s))
           (and (s260-reference-running-input-p a edge rom s)
                (s260-reference-running-input-p b (+ edge (len a)) rom (s260-reference-after-pins a edge rom s))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-active-run-splits s260-binary-pins-in-each-part
                 s260-released-inputs-split-at-any-prefix
                 (:instance s260-exp-no-cancel-appends (prefix a) (suffix b)))
           :in-theory (union-theories '(s260-reference-running-input-p) (theory 'minimal-theory)))))

(defthm s260-last-reference-running-pin-is-released-and-does-not-cancel
  (implies (s260-reference-running-input-p (list p) edge rom s)
           (and (equal p (list 1 (cadr p))) (bitp (cadr p)) (equal (car p) 1)
                (consp (acl2::tp-get :plan s)) (not (s260-reference-cancel-p s))))
  :rule-classes nil
  :hints (("Goal" :use (s260-binary-pin-is-a-pair)
           :in-theory (union-theories '(s260-reference-running-input-p s260-released-inputs-p
                acl2::tp-pins-p s260-model-without-cancel s260-reference-run-active-before-each-pin-p
                endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-physical-clear-free-prefix-and-suffix-compose
  (equal (s260-released-before-clear-p (append a b) prior fixed)
         (and (s260-released-before-clear-p a prior fixed)
              (s260-released-before-clear-p b (s260-state-after-pins a prior fixed) fixed)))
  :hints (("Goal" :induct (s260-state-after-pins a prior fixed)
           :in-theory (union-theories '(s260-state-after-pins s260-released-before-clear-p s260-same-service-state
                                       binary-append endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-extends-a-clear-free-prefix-on-the-next-reference-pin
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (whole (append prefix (list p))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp prefix) (s260-reference-running-input-p whole origin rom running)
                  (s260-released-before-clear-p prefix launched fixed))
             (s260-released-before-clear-p whole launched fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a prefix) (b (list p)) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-last-reference-running-pin-is-released-and-does-not-cancel
                   (edge (+ origin (len prefix))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) running)))
                 (:instance s260-a-live-first-step-prefix-determines-its-next-clear-bit (next-rx (cadr p))))
           :expand ((:free (q fixed) (s260-released-before-clear-p (list p) q fixed))
                    (:free (q fixed) (s260-released-before-clear-p nil q fixed)))
           :in-theory (union-theories '(s260-reference-running-input-p s260-uninterrupted-running-input-p
                   s260-physical-clear-free-prefix-and-suffix-compose (:e consp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Induct on prefixes ending at successive edges of the same run.

(defthmd s260-all-prefixes-with-reference-running-inputs-have-clear-low-reverse
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (pins (acl2::rev back)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-reference-running-input-p pins origin rom running))
             (s260-released-before-clear-p pins launched fixed)))
  :hints (("Goal" :induct (len back) :in-theory (union-theories '(len endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/1" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-first-step-extends-a-clear-free-prefix-on-the-next-reference-pin
                   (prefix (acl2::rev (cdr back))) (p (car back)))
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a (acl2::rev (cdr back))) (b (list (car back)))
                   (edge origin) (rom (s260-trained-tensors)) (s running)))
           :expand ((acl2::rev back))
           :in-theory (union-theories '((:type-prescription acl2::rev) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :expand ((acl2::rev back) (:free (q f) (s260-released-before-clear-p nil q f)))
           :in-theory (union-theories '(endp atom (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-reference-pin-lists-are-proper
  (implies (acl2::tp-pins-p pins) (true-listp pins))
  :hints (("Goal" :induct (len pins) :in-theory (enable acl2::tp-pins-p))))

(defthmd s260-first-run-needs-only-reference-running-inputs
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-reference-running-input-p pins origin rom running))
             (s260-uninterrupted-running-input-p pins launched fixed origin rom running)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-all-prefixes-with-reference-running-inputs-have-clear-low-reverse
                   (back (acl2::rev pins))) s260-reference-pin-lists-are-proper)
           :in-theory (union-theories '(s260-reference-running-input-p s260-uninterrupted-running-input-p
                                       acl2::rev-of-rev acl2::list-fix-when-true-listp)
                                      (theory 'minimal-theory)))))

; State the consequences directly on the two external pins from reset.

(defthmd s260-first-running-prefix-derives-physical-clear-and-the-next-decode
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-service-rise after (list 1 next-rx) fixed))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-reference-running-input-p segment origin rom running))
             (and (s260-released-before-clear-p segment launched fixed)
                  (implies (and (consp (acl2::tp-get :plan ref)) (bitp next-rx))
                           (equal (s260-pin "clear" pre) (if (s260-reference-cancel-p ref) 1 0))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs (pins segment))
                 (:instance s260-a-live-first-step-prefix-determines-its-next-clear-bit (prefix segment)))
           :in-theory (union-theories '(s260-uninterrupted-running-input-p) (theory 'minimal-theory)))))

(defthm stories260k-rtl-first-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (records (s260-observed-trace segment launched fixed origin owner))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-service-rise after (list 1 next-rx) fixed))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-released-inputs-p segment)
                  (s260-model-without-cancel segment origin rom running)
                  (s260-reference-run-active-before-each-pin-p segment origin rom running))
             (and (s260-released-before-clear-p segment launched fixed)
                  (s260-compute-segment-p segment launched fixed)
                  (s260-retired-results-agree segment launched fixed origin rom running)
                  (equal (s260-core-done-bits segment launched fixed)
                         (s260-model-commit-bits segment origin rom running))
                  (equal (s260-record-tx-pins records) (s260-reference-tx-pins segment origin rom running))
                  (implies (and (consp (acl2::tp-get :plan ref)) (bitp next-rx))
                           (equal (s260-pin "clear" pre) (if (s260-reference-cancel-p ref) 1 0))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-running-prefix-derives-physical-clear-and-the-next-decode
                   (launched (mv-nth 0 (s260-instrumented-rise
                                        (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                        (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history)))))
                 stories260k-rtl-an-uninterrupted-first-step-retires-every-reference-result-and-matches-commit-timing
                 stories260k-rtl-the-uart-trace-through-uninterrupted-first-step-completion-matches-the-reference)
           :in-theory (union-theories '(s260-first-run-origin-p s260-reference-running-input-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
