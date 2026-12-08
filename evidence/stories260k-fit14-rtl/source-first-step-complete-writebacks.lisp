(in-package "SV")

(include-book "source-first-step-writeback-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "stage-23/reference-fitted-scratch-reads/reference-fitted-scratch-reads" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Match the reference scratch catalog and trained transaction against the
; source read and write ports. The numerical proofs operate on the program.

(defthmd s260-scratch-catalog-agrees-with-source-ports
  (implies (acl2::m5d-scratch-type bank)
           (and (equal (caddr (acl2::m5d-scratch-type bank)) 1)
                (equal (cadr (acl2::m5d-scratch-type bank)) (s260-observed-write-width bank))
                (equal (cadr (acl2::m5d-scratch-type bank)) (s260-stored-operand-width bank))))
  :hints (("Goal"
           :in-theory (enable acl2::m5d-scratch-type s260-observed-write-width
                              s260-local-write-width s260-scalar-key-p s260-ordinary-description
                              s260-stored-operand-width assoc-equal member-equal)
           :do-not-induct t)))

(defthmd s260-the-observed-destination-is-scalar-cache-or-scratch
  (implies (and (member-equal bank (strip-cars *s14-model-banks*))
                (not (eq bank :unobserved-enable)))
           (or (s260-scalar-key-p bank) (member-equal bank '(:kc :vc))
               (acl2::m5d-scratch-type bank)))
  :hints (("Goal" :in-theory (enable s260-scalar-key-p acl2::m5d-scratch-type
                                    member-equal assoc-equal)
           :do-not-induct t)))

(defthmd s260-trained-coordinate-transaction-is-the-fitted-prefix
  (implies (s14-progress-domain q)
           (equal (s260-trained-coordinate-transaction q tape)
                  (acl2::m5d-fitted-prefix-transaction
                    (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)
                    (acl2::stories260k-fixed-rom) tape)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-legal-registers-identify-live-coordinates
                 (:instance s260-loop-block-and-source-code-select-identical-transactions
                   (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q))
                   (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))
                   (ram (s260-trained-prefix-ram (nth 2 q) (nth 4 q) (nth 5 q)
                                                 (nth 6 q) (nth 7 q) (nth 8 q) tape))
                   (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s260-trained-coordinate-transaction
                          s260-trained-tensors-are-the-original-trained-rom s260-trained-prefix-ram
                          acl2::m5d-fitted-prefix-transaction)
                        (theory 'minimal-theory)))))

(defthmd s260-the-trained-coordinate-retirement-fits-any-scratch-destination
  (b* ((tx (s260-trained-coordinate-transaction q tape)) (bank (car (nth 2 tx))))
    (implies (and (s14-progress-domain q) (acl2::m5d-scratch-type bank))
             (signed-byte-p (s260-observed-write-width bank) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-trained-coordinate-transaction-is-the-fitted-prefix
                 s260-source-legal-registers-identify-live-coordinates
                 (:instance acl2::m5d-fitted-every-scheduled-scratch-store-value-fits
                   (acl2::pc (nth 2 q)) (acl2::age (nth 3 q)) (acl2::i (nth 4 q))
                   (acl2::j (nth 5 q)) (acl2::k (nth 6 q)) (acl2::ell (nth 7 q))
                   (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)) (acl2::tape tape))
                 (:instance s260-scratch-catalog-agrees-with-source-ports
                   (bank (car (nth 2 (s260-trained-coordinate-transaction q tape))))))
           :in-theory (union-theories '(acl2::m5d-scratch-write-fits acl2::m5d-scratch-value-fits
                                        (:e equal))
                        (theory 'minimal-theory)))))

; A selected reference scratch operand fits the measured source read width.

(defthmd s260-a-reached-reference-scratch-operand-fits-the-source-read-port
  (b* ((rom (s260-trained-tensors))
       (ref (s260-reference-after-pins history edge rom (acl2::tp-reset)))
       (bank (car addr))
       (arg (assoc-equal addr (cadr (acl2::m5d-inflight rom ref)))))
    (implies (and (s14-progress-domain q)
                  (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor q))
                  (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 q)))
                  (consp (acl2::tp-get :plan ref))
                  (consp (cdr addr)) (acl2::m5d-scratch-type bank) arg)
             (signed-byte-p (s260-stored-operand-width bank) (cadr arg))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-legal-registers-identify-live-coordinates
                 s260-canonical-logical-cursor-in-a-running-state
                 (:instance acl2::m5d-reached-every-selected-ordinary-scratch-read-value-fits
                   (acl2::history history) (acl2::edge edge) (acl2::addr addr)
                   (acl2::pc (nth 2 q)) (acl2::age (nth 3 q)) (acl2::i (nth 4 q))
                   (acl2::j (nth 5 q)) (acl2::k (nth 6 q)) (acl2::ell (nth 7 q))
                   (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)))
                 (:instance s260-scratch-catalog-agrees-with-source-ports (bank (car addr)))
                 (:instance acl2::m5d-selected-scratch-transaction-argument-is-the-original-read
                   (acl2::addr addr)
                   (acl2::decoded
                     (acl2::tp-decode
                       (car (acl2::tp-get :plan
                             (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))
                       (nfix (acl2::tp-get :index
                              (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))))
                   (acl2::ram (acl2::tp-get :ram
                               (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))
                   (acl2::rom (s260-trained-tensors))
                   (acl2::tape (acl2::tp-get :tape
                                (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-trained-tensors-are-the-original-trained-rom
                         s260-reference-shadow-runs-the-same-pin-history acl2::m5d-original-scratch-site-p
                         acl2::m5d-scratch-read-value-fits acl2::m5d-scratch-value-fits acl2::m5d-inflight
                         (:e equal))
                                      (theory 'minimal-theory)))))

; The exact port widths suffice for all nonterminal first-STEP writes.

(defthmd s260-a-first-step-scratch-writeback-fits-its-destination
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-core-matches-running-model ending fixed model rom)
                  (consp (acl2::tp-get :plan model))
                  (acl2::m5d-scratch-type (car (nth 2 tx))))
             (signed-byte-p (s260-observed-write-width (car (nth 2 tx))) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
                 (:instance s260-the-trained-coordinate-retirement-fits-any-scratch-destination
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                          (s260-source-configuration)))
                   (tape (acl2::tp-get :tape (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                                        s260-core-matches-running-model)
                                      (theory 'minimal-theory)))))

(defthmd s260-running-inputs-suffice-for-every-first-step-writeback-range
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list (list 1 finish-rx))) origin rom running))
             (signed-byte-p (s260-observed-write-width (car (nth 2 tx))) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 s260-a-first-step-scratch-writeback-fits-its-destination
                 s260-a-reached-first-step-scalar-retirement-fits-its-port
                 s260-running-inputs-suffice-for-the-first-step-cache-result-range
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-active-reference-write-selects-a-known-destination-bank
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-the-observed-destination-is-scalar-cache-or-scratch
                   (bank (car (nth 2 (acl2::m5d-inflight (s260-trained-tensors)
                                     (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-every-first-step-nonterminal-writeback-record-satisfies-v2
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history))) (origin (1+ owner)) (edge (+ origin (len segment)))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       (tx (acl2::m5d-inflight rom model))
       (seq (append history (cons (list 1 rx) pins)))
       (record (nth edge (s260-observed-from-reset seq powerup))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1)
                  (bitp rx) (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p pins origin rom running)
                  (equal (acl2::tp-get :age model) (1- (acl2::tp-slot (car tx))))
                  (not (mv-nth 2 (acl2::tp-cycle p edge rom model))))
             (acl2::tp-v2-matches (list p) (list record) edge rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-first-step-nonterminal-writeback-record-matches-v2-at-its-destination-width
                 (:instance s260-running-inputs-suffice-for-every-first-step-writeback-range
                   (launched (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup)
                                                         (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                    (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory))))
  :rule-classes nil)
