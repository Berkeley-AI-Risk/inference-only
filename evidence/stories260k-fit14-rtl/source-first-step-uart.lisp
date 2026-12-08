(in-package "SV")

(include-book "source-first-step-winner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-serial" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Check the physical length and cached registers on a released edge.

(defthmd s260-count-equations-hold-for-the-whole-service
  (s260-configured-port-step-okp '("length" "cached") *s260-length-inputs* *s260-length-inputs*
                                *s260-parked-count-eqs* (s260-instrumented-ports) (car (s260-machine))
                                '(("clk" . 0) ("rst_n" . 1)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-configured-port-step-okp)
                                             (:e s260-instrumented-ports) (:e s260-machine) (:e car))
                                            (theory 'minimal-theory)))))

(defthmd s260-count-ports-follow-checked-equations-on-a-released-edge
  (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (bitp rx)
             (equal (s260-port-values '("length" "cached") post)
                    (svexlist-eval *s260-parked-count-eqs*
                                   (pairlis$ *s260-length-inputs* (s260-port-values *s260-length-inputs* pre))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-count-equations-hold-for-the-whole-service
                 (:instance s260-configured-port-step-denotes
                   (outputs '("length" "cached")) (inputs *s260-length-inputs*) (locals *s260-length-inputs*)
                   (exprs *s260-parked-count-eqs*) (table (s260-instrumented-ports)) (next (car (s260-machine)))
                   (bindings '(("clk" . 0) ("rst_n" . 1))) (rst 1)))
           :in-theory (union-theories '(s260-instrumented-rise s260-bit-pins-are-four-state s260-binding-agrees-p
                                       s260-driving-lookup-with-pin-priority mv-nth (:e zp) (:e binary-+)
                                       (:e svar-p) (:e svar-fix) (:e integerp) (:e 4vec-p) (:e 4vec-fix)
                                       (:e equal) (:e consp) (:e cdr) (:e car) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(fgl::def-fgl-thm s260-binary-count-transition-with-done-and-no-clear-or-append
  (implies (and (bitp done) (unsigned-byte-p 8 length) (unsigned-byte-p 8 cached))
           (equal (svexlist-eval *s260-parked-count-eqs*
                                 (pairlis$ *s260-length-inputs* (list 1 0 done 0 length cached)))
                  (if (equal done 1) (list (loghead 8 (1+ length)) length) (list length cached))))
  :rule-classes nil)

(defthmd s260-released-count-output-on-done
  (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed))
       (done (s260-pin "done" pre)) (length (s260-pin "length" pre)) (cached (s260-pin "cached" pre)))
    (implies (and (bitp rx) (equal (s260-pin "clear" pre) 0) (equal (s260-pin "append_ok" pre) 0)
                  (bitp done) (unsigned-byte-p 8 length) (unsigned-byte-p 8 cached))
             (equal (s260-port-values '("length" "cached") post)
                    (if (equal done 1) (list (loghead 8 (1+ length)) length) (list length cached)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-count-ports-follow-checked-equations-on-a-released-edge
                 (:instance s260-rst-pin-follows-input (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "rst_n") (pins (list 1 rx)))
                 (:instance s260-parked-tape-fields (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-binary-count-transition-with-done-and-no-clear-or-append
                   (done (s260-pin "done" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (length (s260-pin "length" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (cached (s260-pin "cached" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '((:e s260-original-name-p) (:e bitp) (:e equal) (:e consp) (:e cdr) (:e car) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-length-and-cached-snapshot
  (equal (s260-port-values '("length" "cached") pre)
         (list (s260-pin "length" pre) (s260-pin "cached" pre)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin))))

(defthmd s260-done-updates-the-released-service-counts
  (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (done (s260-pin "done" pre)) (length (s260-pin "length" pre)) (cached (s260-pin "cached" pre)))
    (implies (and (bitp rx) (equal (s260-pin "clear" pre) 0) (equal (s260-pin "append_ok" pre) 0)
                  (bitp done) (unsigned-byte-p 8 length) (unsigned-byte-p 8 cached))
             (and (equal (s260-saved-table prior fixed) (list length cached))
                  (equal (s260-saved-table next fixed)
                         (if (equal done 1) (list (loghead 8 (1+ length)) length) (list length cached))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-count-output-on-done
                 (:instance s260-carry-table (pins (list 1 rx)))
                 (:instance s260-length-and-cached-snapshot
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '((:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

; Derive the UART interface from the aligned core and the exact winner.

(defund s260-saved-table-byte-counters-p (prior fixed)
  (let ((counts (s260-saved-table prior fixed)))
    (and (unsigned-byte-p 8 (car counts)) (unsigned-byte-p 8 (cadr counts)))))

(defthmd s260-an-eight-bit-count-pair-has-eight-bit-components
  (implies (and (equal counts (list length cached))
                (unsigned-byte-p 8 (car counts)) (unsigned-byte-p 8 (cadr counts)))
           (and (unsigned-byte-p 8 length) (unsigned-byte-p 8 cached))))

(defthmd s260-released-service-counts-have-the-widths-of-their-registered-values
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (s260-saved-table-byte-counters-p prior fixed)
             (and (unsigned-byte-p 8 (s260-pin "length" pre))
                  (unsigned-byte-p 8 (s260-pin "cached" pre)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-carry-table (pins (list 1 rx)))
                 (:instance s260-length-and-cached-snapshot
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-an-eight-bit-count-pair-has-eight-bit-components
                   (counts (s260-saved-table prior fixed))
                   (length (s260-pin "length" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (cached (s260-pin "cached" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '(s260-saved-table-byte-counters-p car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-cancel-means-the-parser-issued-clear
  (implies (not (acl2::tp-get :tx s))
           (iff (s260-reference-cancel-p s) (s14-clear-frame-p (s260-nonrunning-frame s))))
  :hints (("Goal" :in-theory (union-theories '(s260-reference-cancel-p s14-clear-frame-p s260-nonrunning-frame
                                             s260-incoming-packet s260-nonrunning-view acl2::tp-kind nth endp atom
                                             (:e zp) (:e binary-+) (:e equal))
                                            (theory 'minimal-theory)))))

(defthmd s260-a-matched-running-edge-has-the-required-physical-uart-contacts
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (s260-winning-scalar-agrees-at-finishing-site prior fixed s)
                  (unsigned-byte-p 9 (acl2::tp-read '(:winner) (acl2::m5d-final-ram rom s) nil nil))
                  (s260-saved-table-byte-counters-p prior fixed))
             (s260-running-core-contacts-p p prior fixed edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-aligned-engine-has-a-plan s260-reference-cancel-means-the-parser-issued-clear
                 s260-released-service-counts-have-the-widths-of-their-registered-values
                 s260-running-pin-preserves-the-planned-reference-result s260-winner-pin-agrees-with-the-nine-commit-bits
                 (:instance s260-first-run-done-at-pair (p (list 1 rx)))
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-domain-establishes-running-signals
                   (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-real-tape-write-busy-and-done-are-the-core-pins (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "busy") (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "done") (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "winner") (pins (list 1 rx))))
           :in-theory (union-theories '(s260-running-core-contacts-p s260-running-sample-p
                                       s260-core-matches-running-model acl2::loghead-identity
                                       len car-cons cdr-cons (:e bitp) (:e consp) (:e s260-original-name-p)
                                       (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory)))))

; The accepted STEP and every running clock keep the counter widths.

(defthmd s260-the-accepted-first-step-starts-with-eight-bit-table-counters
  (implies (s260-first-run-origin-p history rx powerup launched running origin)
           (s260-saved-table-byte-counters-p launched (s260-source-configuration)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-launch-context-from-reset (rom (s260-trained-tensors)))
                 (:instance s260-command-effects-and-length-on-source
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
                 (:instance s260-nonrunning-facts-at-launch
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-reached-length-is-eight-bits
                   (tape (acl2::tp-get :tape (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-command-invariant
                                       s260-command-next-length s260-saved-table-byte-counters-p
                                       car-cons cdr-cons (:e unsigned-byte-p) (:e eql) eql (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-eight-bit-components-form-an-eight-bit-count-pair
  (implies (and (equal counts (list length cached))
                (unsigned-byte-p 8 length) (unsigned-byte-p 8 cached))
           (and (unsigned-byte-p 8 (car counts)) (unsigned-byte-p 8 (cadr counts)))))

(defthmd s260-a-correct-running-reply-edge-keeps-the-counter-widths
  (b* ((p (list 1 rx)) ((mv next & &) (s260-instrumented-rise prior p fixed)))
    (implies (and (bitp rx) (s260-running-core-contacts-p p prior fixed edge rom s)
                  (s260-matched-serial-state prior fixed s g) (s260-saved-table-byte-counters-p prior fixed))
             (s260-saved-table-byte-counters-p next fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-running-parser-and-uart-follow-the-service-through-the-completion-reply
                 s260-released-service-counts-have-the-widths-of-their-registered-values
                 s260-done-updates-the-released-service-counts
                 (:instance s260-eight-bit-components-form-an-eight-bit-count-pair
                   (counts (s260-saved-table (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed))
                   (length (s260-pin "length" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (cached (s260-pin "cached" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
                 (:instance s260-eight-bit-components-form-an-eight-bit-count-pair
                   (counts (s260-saved-table (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed))
                   (length (loghead 8 (1+ (s260-pin "length" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
                   (cached (s260-pin "length" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '(s260-running-core-contacts-p s260-saved-table-byte-counters-p
                                       car-cons cdr-cons (:e bitp) (:e equal)
                                       (:rewrite bitops::unsigned-byte-p-of-loghead) (:e <) (:e nfix))
                                      (theory 'minimal-theory)))))

(defthmd s260-binary-edge-keeps-typed-counters-and-establishes-its-uart-contacts
  (b* (((mv next pre &) (s260-service-rise prior p fixed)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (s260-winning-scalar-agrees-at-finishing-site prior fixed s)
                  (unsigned-byte-p 9 (acl2::tp-read '(:winner) (acl2::m5d-final-ram rom s) nil nil))
                  (s260-saved-table-byte-counters-p prior fixed)
                  (s260-matched-serial-state prior fixed s g))
             (and (s260-running-core-contacts-p p prior fixed edge rom s)
                  (s260-saved-table-byte-counters-p next fixed))))
  :hints (("Goal" :use (s260-binary-pin-is-a-pair
                 (:instance s260-a-matched-running-edge-has-the-required-physical-uart-contacts (rx (cadr p)))
                 (:instance s260-a-correct-running-reply-edge-keeps-the-counter-widths (rx (cadr p))))
           :in-theory (union-theories '(s260-same-service-state (:e bitp)) (theory 'minimal-theory)))))

; Compose the receiver and transmitter refinement through completion.

(defthmd s260-correct-running-history-establishes-all-physical-uart-contacts
  (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
                (s260-retired-results-agree pins prior fixed edge rom s)
                (s260-winning-scalar-agrees-at-finishing-site prior fixed s)
                (unsigned-byte-p 9 (acl2::tp-read '(:winner) (acl2::m5d-final-ram rom s) nil nil))
                (s260-saved-table-byte-counters-p prior fixed)
                (s260-matched-serial-state prior fixed s g))
           (s260-running-core-history-p pins prior fixed edge rom s))
  :hints (("Goal" :induct (s260-compute-serial-induction pins prior fixed edge rom s g owner)
           :in-theory (union-theories '(s260-compute-serial-induction endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-binary-edge-keeps-typed-counters-and-establishes-its-uart-contacts (p (car pins)))
                 (:instance s260-running-record-on-one-edge (p (car pins)))
                 (:instance s260-finishing-site-winner-agreement-on-one-binary-pin (p (car pins)))
                 (:instance s260-binary-running-pin-preserves-the-planned-reference-result (p (car pins)))
                 (:instance s260-first-run-done-at-pair (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s) (s260-retired-results-agree pins prior fixed edge rom s)
                    (s260-running-core-history-p pins prior fixed edge rom s)
                    (:free (begin model) (s260-running-core-history-p
                                           (cdr pins) begin fixed (1+ (nfix edge)) rom model)))
           :in-theory (union-theories '(s260-same-service-state endp atom car-cons cdr-cons (:e equal) (:e bitp))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-running-core-history-p pins prior fixed edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

(defthmd s260-the-accepted-first-step-enters-with-matched-serial-state
  (implies (s260-first-run-origin-p history rx powerup launched running origin)
           (s260-matched-serial-state launched (s260-source-configuration) running nil))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-first-accepted-step-enters-with-matched-serial-state
                   (rom (s260-trained-tensors))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory)))))

(defthmd s260-first-step-running-uart-contacts-agree-throughout
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-uninterrupted-running-input-p segment launched fixed origin rom running))
             (and (natp origin) (s260-matched-serial-state launched fixed running nil)
                  (s260-running-core-history-p segment launched fixed origin rom running))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry s260-first-run-matches-without-assumed-retirements
                 s260-first-run-origin-has-not-entered-the-finishing-site s260-the-planned-first-step-winner-is-nine-bits-at-launch
                 s260-the-accepted-first-step-starts-with-eight-bit-table-counters s260-the-accepted-first-step-enters-with-matched-serial-state
                 (:instance s260-correct-running-history-establishes-all-physical-uart-contacts
                   (pins segment) (prior launched) (edge origin) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration)) (s running) (g nil)))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-uart-trace-through-uninterrupted-first-step-completion-matches-the-reference
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (records (s260-observed-trace segment launched fixed origin owner))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (gn (s260-compute-ghost-after-pins segment launched fixed origin rom running nil)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-released-before-clear-p segment launched fixed)
                  (s260-model-without-cancel segment origin rom running)
                  (s260-reference-run-active-before-each-pin-p segment origin rom running))
             (and (equal (s260-record-tx-pins records) (s260-reference-tx-pins segment origin rom running))
                  (s260-matched-serial-state after fixed ref gn))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-running-uart-contacts-agree-throughout
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history)))))
                 (:instance stories260k-rtl-running-uart-history-needs-only-the-core-completion-and-winner-interface
                   (pins segment) (owner (1+ (len history))) (edge (1+ (1+ (len history)))) (g nil)
                   (prior (mv-nth 0 (s260-instrumented-rise
                                    (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                    (list 1 rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                               (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-uninterrupted-running-input-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
