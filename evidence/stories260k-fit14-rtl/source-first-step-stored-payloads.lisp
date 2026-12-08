(in-package "SV")

(include-book "source-first-step-complete-writebacks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; An operand is identified by its argument position even when other
; operands use the same address. Each occurrence reads the same RAM word.

(defthmd s260-reference-stored-argument-pair-denotes-a-read
  (implies (and (member-equal pair (acl2::tp-args operands env ram rom tape))
                (consp (car pair)))
           (equal (cadr pair) (acl2::tp-read (car pair) ram rom tape)))
  :hints (("Goal" :induct (acl2::tp-args operands env ram rom tape)
           :in-theory (e/d (acl2::tp-args member-equal) (acl2::tp-read acl2::tp-address acl2::tp-index)))))

(defthmd s260-scratch-argument-pair-denotes-a-read-including-repeated-keys
  (b* ((tx (acl2::tp-transaction decoded ram rom tape)))
    (implies (and (member-equal pair (cadr tx)) (consp (car pair)) (acl2::m5d-scratch-type (caar pair)))
             (equal (cadr pair) (acl2::tp-read (car pair) ram rom tape))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-reference-stored-argument-pair-denotes-a-read
                   (operands (cddar decoded)) (env (cadr decoded))))
           :in-theory (union-theories '(acl2::tp-transaction acl2::member-of-append
                           (:e acl2::m5d-scratch-type) car-cons cdr-cons
                           member-equal (:e member-equal) (:e equal) (:e consp))
                          (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s260-a-member-argument-key-occurs-in-assoc
  (implies (and (member-equal pair args) (consp (car pair)))
           (assoc-equal (car pair) args))
  :hints (("Goal" :induct (member-equal pair args)
           :in-theory (union-theories '(member-equal assoc-equal endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-every-selected-scratch-pair-fits-the-source-read-port
  (b* ((rom (s260-trained-tensors))
       (ref (s260-reference-after-pins history edge rom (acl2::tp-reset)))
       (addr (car pair))
       (bank (caar pair))
       (args (cadr (acl2::m5d-inflight rom ref))))
    (implies (and (s14-progress-domain q)
                  (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor q))
                  (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 q)))
                  (consp (acl2::tp-get :plan ref))
                  (consp addr) (consp (cdr addr)) (acl2::m5d-scratch-type bank)
                  (member-equal pair args))
             (signed-byte-p (s260-stored-operand-width bank) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-legal-registers-identify-live-coordinates
                 s260-canonical-logical-cursor-in-a-running-state
                 (:instance s260-a-member-argument-key-occurs-in-assoc
                   (args (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                (s260-reference-after-pins history edge (s260-trained-tensors)
                                                           (acl2::tp-reset))))))
                 (:instance acl2::m5d-reached-every-selected-ordinary-scratch-read-value-fits
                   (acl2::history history) (acl2::edge edge) (acl2::addr (car pair))
                   (acl2::pc (nth 2 q)) (acl2::age (nth 3 q)) (acl2::i (nth 4 q))
                   (acl2::j (nth 5 q)) (acl2::k (nth 6 q)) (acl2::ell (nth 7 q))
                   (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)))
                 (:instance s260-scratch-catalog-agrees-with-source-ports (bank (caar pair)))
                 (:instance s260-scratch-argument-pair-denotes-a-read-including-repeated-keys
                   (decoded
                     (acl2::tp-decode
                       (car (acl2::tp-get :plan
                             (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))
                       (nfix (acl2::tp-get :index
                              (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))))
                   (ram (acl2::tp-get :ram
                               (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))
                   (rom (s260-trained-tensors))
                   (tape (acl2::tp-get :tape
                                (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-trained-tensors-are-the-original-trained-rom
                         s260-reference-shadow-runs-the-same-pin-history acl2::m5d-original-scratch-site-p
                         acl2::m5d-scratch-read-value-fits acl2::m5d-scratch-value-fits acl2::m5d-inflight
                         (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-nonempty-selected-argument-is-in-the-transaction
  (implies (consp (nth index args)) (member-equal (nth index args) args))
  :hints (("Goal" :induct (nth index args)
           :in-theory (union-theories '(nth member-equal zp endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-every-indexed-scratch-operand-at-an-aligned-source-state-fits
  (b* ((rom (s260-trained-tensors))
       (ref (s260-reference-after-pins history edge rom (acl2::tp-reset)))
       (pair (nth index (cadr (acl2::m5d-inflight rom ref))))
       (addr (car pair)) (bank (car addr)))
    (implies (and (s260-core-matches-running-model prior fixed ref rom)
                  (s260-last-position-agrees-with-tape prior fixed ref)
                  (consp (cdr addr)) (acl2::m5d-scratch-type bank))
             (signed-byte-p (s260-stored-operand-width bank) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-aligned-engine-has-a-plan
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-a-nonempty-selected-argument-is-in-the-transaction
                   (args (cadr (acl2::m5d-inflight (s260-trained-tensors)
                     (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-every-selected-scratch-pair-fits-the-source-read-port
                   (q (s260-saved-cursor prior fixed))
                   (pair (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors)
                     (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                                        atom endp)
                                      (theory 'minimal-theory)))))

; Check the indexed addresses of the fixed program and the measured bank.

(defthmd s260-a-stored-bank-is-scalar-or-ordinary-scratch
  (implies (s260-stored-operand-bank-p bank)
           (or (s260-scalar-key-p bank) (acl2::m5d-scratch-type bank)))
  :hints (("Goal" :in-theory (enable s260-stored-operand-bank-p s260-scalar-key-p
                                    acl2::m5d-scratch-type member-equal assoc-equal)
           :do-not-induct t)))

(defun s260-ordinary-templates-have-an-index-p (args)
  (if (endp args)
      t
    (and (implies (acl2::m5d-scratch-type (caar args)) (consp (cdar args)))
         (s260-ordinary-templates-have-an-index-p (cdr args)))))

(defun s260-program-ordinary-templates-have-indices-p (program)
  (if (endp program)
      t
    (and (s260-ordinary-templates-have-an-index-p (cddar program))
         (s260-program-ordinary-templates-have-indices-p (cdr program)))))

(defthmd s260-insn-ordinary-templates-have-indices
  (implies (s260-program-ordinary-templates-have-indices-p program)
           (s260-ordinary-templates-have-an-index-p (cddr (nth pc program))))
  :hints (("Goal" :induct (nth pc program)
           :in-theory (union-theories '(nth s260-program-ordinary-templates-have-indices-p
                                          (:e s260-ordinary-templates-have-an-index-p) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-ordinary-scratch-template-has-an-index
  (b* ((arg (nth index args)))
    (implies (and (s260-ordinary-templates-have-an-index-p args)
                  (acl2::m5d-scratch-type (car arg)))
             (consp (cdr arg))))
  :hints (("Goal" :induct (nth index args)
           :in-theory (union-theories '(nth s260-ordinary-templates-have-an-index-p
                                          (:e acl2::m5d-scratch-type) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-indexed-operand-address-keeps-an-index
  (implies (consp (cdr arg))
           (consp (cdr (acl2::tp-address arg env))))
  :hints (("Goal"
           :expand ((acl2::tp-indices (cdr arg) env))
           :in-theory (union-theories '(acl2::tp-address cdr-cons atom endp)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-decoded-ordinary-scratch-address-has-an-index
  (b* ((arg (s260-source-operand-template pc index)))
    (implies (acl2::m5d-scratch-type (car arg))
             (consp (cdr (acl2::tp-address arg env)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-insn-ordinary-templates-have-indices (program *s14-pc-insns*))
                 (:instance s260-an-ordinary-scratch-template-has-an-index
                   (args (cddr (nth pc *s14-pc-insns*))))
                 (:instance s260-an-indexed-operand-address-keeps-an-index
                   (arg (s260-source-operand-template pc index))))
           :in-theory (union-theories '(s260-source-operand-template s260-address-instruction
                                        (:e s260-program-ordinary-templates-have-indices-p)
                                        car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-scratch-argument-position-fits-its-source-width
  (b* ((rom (s260-trained-tensors))
       (ref (s260-reference-after-pins history edge rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (bank (car (s260-source-operand-template pc index)))
       (pair (nth index (cadr (acl2::m5d-inflight rom ref)))))
    (implies (and (s260-core-matches-running-model prior fixed ref rom)
                  (s260-last-position-agrees-with-tape prior fixed ref)
                  (s260-stored-argument-position-p pc index)
                  (not (s260-scalar-key-p bank)))
             (signed-byte-p (s260-stored-operand-width bank) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-stored-position-selects-a-register
                   (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance s260-a-stored-bank-is-scalar-or-ordinary-scratch
                   (bank (car (s260-source-operand-template (nth 2 (s260-saved-cursor prior fixed)) index))))
                 (:instance s260-named-or-scratch-argument-of-the-current-instruction-identifies-the-reference-pair
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-a-decoded-ordinary-scratch-address-has-an-index
                   (pc (nth 2 (s260-saved-cursor prior fixed)))
                   (env (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed))
                                                  (nth 5 (s260-saved-cursor prior fixed))
                                                  (nth 6 (s260-saved-cursor prior fixed))
                                                  (nth 7 (s260-saved-cursor prior fixed))
                                                  (nth 8 (s260-saved-cursor prior fixed)))))
                 s260-every-indexed-scratch-operand-at-an-aligned-source-state-fits)
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-live-first-step-prefix-has-valid-source-tape-extent
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (acl2::tp-pins-p segment)
                  (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment origin rom running)
                  (consp (acl2::tp-get :plan model)))
             (and (s260-core-matches-running-model ending fixed model rom)
                  (s260-last-position-agrees-with-tape ending fixed model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-establishes-actual-model-agreement
                   (rom (s260-trained-tensors)))
                 (:instance s260-last-position-agrees-at-first-launch (rom (s260-trained-tensors)))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (edge origin) (rom (s260-trained-tensors)) (s running)))
           :in-theory (union-theories '(s260-first-run-origin-p eql)
                                      (theory 'minimal-theory)))))

(defthmd s260-every-first-step-stored-argument-fits-its-source-width
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (bank (car (s260-source-operand-template pc index)))
       (pair (nth index (cadr (acl2::m5d-inflight rom model)))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (acl2::tp-pins-p segment)
                  (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment origin rom running)
                  (consp (acl2::tp-get :plan model))
                  (s260-stored-argument-position-p pc index))
             (signed-byte-p (s260-stored-operand-width bank) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-live-first-step-prefix-has-valid-source-tape-extent
                 s260-reached-stored-argument-has-a-known-width-and-every-scalar-fits
                 (:instance s260-an-aligned-scratch-argument-position-fits-its-source-width
                   (history (append history (cons (list 1 rx) segment)))
                   (edge 1)
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-reference-after-the-launch-and-running-segment)
                                      (theory 'minimal-theory)))))

; Connect the exact signed integers to the fetch and issue samples.

(defthmd s260-stored-fetch-payload-from-reference-inputs
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (bank (car (s260-source-operand-template pc index)))
       (pair (nth index (cadr (acl2::m5d-inflight rom model))))
       (p (list 1 fetch-rx))
       (width (s260-stored-operand-width bank))
       (post (mv-nth 2 (s260-instrumented-rise ending p fixed))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp fetch-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-stored-argument-position-p pc index))
             (equal (s260-pin-word (s260-stored-operand-pin bank post) width t) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 fetch-rx)))))
                 (:instance s260-the-first-completion-edge-is-reached-with-matched-computation
                   (finish-rx fetch-rx))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 s260-every-first-step-stored-argument-fits-its-source-width
                 s260-reached-stored-argument-has-a-defining-write-and-its-fetched-bits
                 s260-reached-stored-argument-has-a-known-width-and-every-scalar-fits
                 (:instance s260-the-last-store-to-a-read-register-matches-after-a-correct-retirement-prefix
                   (addr (car (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-stored-position-selects-a-register
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                                (s260-source-configuration))))))
           :in-theory (union-theories '(s260-observing-a-signed-word-restores-its-exact-value
                                        s260-first-run-origin-p s260-matching-running-prefix-p
                                        (:e equal) eq eql)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-first-step-stored-fetch-payloads-equal-the-reference-integers
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (bank (car (s260-source-operand-template pc index)))
       (pair (nth index (cadr (acl2::m5d-inflight rom model))))
       (p (list 1 fetch-rx))
       (post (mv-nth 2 (s260-instrumented-rise ending p fixed))))
    (implies (and (acl2::tp-pins-p history)
                  (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1)
                  (bitp rx) (true-listp segment) (bitp fetch-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-stored-argument-position-p pc index))
             (equal (s260-pin-word (s260-stored-operand-pin bank post) (s260-stored-operand-width bank) t)
                    (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-stored-fetch-payload-from-reference-inputs
                   (launched (mv-nth 0 (s260-instrumented-rise
                               (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                               (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                             (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-first-step-stored-arguments-denote-exact-integers-on-the-issue-bus
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (edge (+ (len segment) origin))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       ((mv s1 pre0 &) (s260-service-rise ending p0 fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
       (issue (mv-nth 1 (s260-service-rise s2 p2 fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom model)))
       (pair (nth index (cadr (acl2::m5d-inflight rom model))))
       (wire (nth index (s260-port-values (s260-operand-outputs) issue))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (consp (acl2::tp-get :plan model))
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (acl2::tp-get :age model) 0)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1))
                  (s260-stored-argument-position-p pc index))
             (and (equal (s260-core-pin "age" issue) 2)
                  (s260-fast-bus-denotes wire pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-every-first-step-stored-argument-fits-its-source-width
                 s260-a-live-first-step-prefix-has-valid-source-tape-extent
                 (:instance s260-named-or-scratch-argument-of-the-current-instruction-identifies-the-reference-pair
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 stories260k-rtl-every-scalar-and-scratch-argument-reaches-the-issue-bus-with-its-reference-storage-bits-after-correct-retirements)
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                                        s260-fast-bus-denotes s260-stored-word-encoding-is-numeric
                                        (:type-prescription acl2::loghead-type) natp)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-intake-context-follows-from-the-external-inputs
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       (intake (list p0 p1 p2))
       (whole (append segment intake))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (at (+ origin (len segment)))
       ((mv after0 pre0 &) (s260-service-rise prior p0 fixed))
       ((mv & pre1 &) (s260-service-rise after0 p1 fixed))
       (m1 (mv-nth 0 (acl2::tp-cycle p0 at rom s))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment)
                  (s260-reference-running-input-p whole origin rom running))
             (and (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (consp (acl2::tp-get :plan s))
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1))
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx)))))
                 (:instance s260-first-run-matches-without-assumed-retirements
                   (segment (append segment (list (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx)))))
                 (:instance s260-clear-free-history-splits
                   (a segment) (b (list (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx)))
                   (prior launched) (fixed (s260-source-configuration)))
                 (:instance s260-reference-active-run-splits
                   (a segment) (b (list (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx)))
                   (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix
                   (a segment) (b (list (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx)))
                   (prior launched) (fixed (s260-source-configuration))
                   (edge origin) (rom (s260-trained-tensors)) (s running)))
           :in-theory (union-theories '(s260-uninterrupted-running-input-p s260-matching-running-prefix-p
                         s260-released-before-clear-p s260-model-without-cancel
                         s260-reference-run-active-before-each-pin-p acl2::tp-pins-p
                         nfix natp (:e consp) (:e equal) (:e binary-+) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-observer-decodes-the-signed-operand-bus
  (implies (s260-fast-bus-denotes word pair)
           (equal (s260-pin-word word 64 t) (cadr pair)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-observing-a-signed-word-restores-its-exact-value
                   (width 64) (value (logext 64 word))))
           :in-theory (union-theories '(s260-fast-bus-denotes acl2::loghead-identity
                         bitops::cancel-logext-under-loghead bitops::signed-byte-p-of-logext
                         (:e equal) (:e posp) (:e <))
                                      (theory 'minimal-theory)))))

(defthmd s260-stored-issue-payload-from-reference-intake-pins
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       (before-issue (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise ending p0 fixed)) p1 fixed)))
       (sample (mv-nth 1 (s260-instrumented-rise before-issue p2 fixed)))
       (pair (nth index (cadr (acl2::m5d-inflight rom model))))
       (wire (nth index (s260-port-values (s260-operand-outputs) sample))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment)
                  (s260-reference-running-input-p (append segment (list p0 p1 p2)) origin rom running)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-stored-argument-position-p pc index))
             (equal (s260-pin-word wire 64 t) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-step-intake-context-follows-from-the-external-inputs
                 s260-first-step-stored-arguments-denote-exact-integers-on-the-issue-bus
                 (:instance commutativity-of-+ (x origin) (y (len segment)))
                 (:instance s260-original-groups-on-both-edges
                   (paths (s260-operand-outputs)) (fixed (s260-source-configuration))
                   (prior (mv-nth 0 (s260-service-rise
                              (mv-nth 0 (s260-service-rise
                                          (s260-state-after-pins segment launched (s260-source-configuration))
                                          (list 1 fetch-rx) (s260-source-configuration)))
                              (list 1 wait-rx) (s260-source-configuration))))
                   (pins (list 1 issue-rx))))
           :in-theory (union-theories '(s260-observer-decodes-the-signed-operand-bus
                         (:e s260-projected-paths-known-p) (:e s260-machine) (:e s260-operand-outputs))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-first-step-stored-issue-payloads-equal-the-reference-integers
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       (before-issue (s260-state-after-pins (list p0 p1) ending fixed))
       (sample (mv-nth 1 (s260-instrumented-rise before-issue p2 fixed)))
       (pair (nth index (cadr (acl2::m5d-inflight rom model))))
       (wire (nth index (s260-port-values (s260-operand-outputs) sample))))
    (implies (and (acl2::tp-pins-p history)
                  (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1)
                  (bitp rx) (true-listp segment)
                  (s260-reference-running-input-p (append segment (list p0 p1 p2)) origin rom running)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-stored-argument-position-p pc index))
             (equal (s260-pin-word wire 64 t) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-stored-issue-payload-from-reference-intake-pins
                   (launched (mv-nth 0 (s260-instrumented-rise
                             (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                             (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                            (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-state-after-pins s260-same-service-state
                                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
