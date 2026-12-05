; Project fitted controls to the decisions observed by the UART protocol.
(in-package "SV")
(include-book "fitted-trained-accepted-live-arithmetic-complete" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-an-accepted-live-step-establishes-the-pre-scoring-control-history
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (history (ts-fb-ticks score 0 pins)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p end pins start))
   (and (ts-lpos-request-precursor-p rst rx prior regs cached pins)
        (ts-exp-contacts-p history start))))
 :hints (("Goal" :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
      (:instance ts-issue-every-accepted-live-prefix-derives-the-arithmetic-source-contacts
         (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
         (n (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx prior)))
      ts-lpos-the-accepted-step-derives-arithmetic-handshakes-from-the-issued-operands
      ts-lpos-the-accepted-step-derives-all-pre-scoring-control-from-the-engine-contacts)
   :in-theory (union-theories '(ts-lpos-request-commit-clock ts-lpos-request-before-scoring-clock natp posp
      (:type-prescription ts-lpos-request-projection-clock) acl2::associativity-of-+
      acl2::commutativity-of-+ acl2::fold-consts-in-+ (:e integerp) (:e equal) (:e binary-+) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-an-accepted-live-step-keeps-serial-controls-defined-through-commit
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-nc-live-window-p end pins start))
    (ts-link-core-history-p (cons (list rst rx) (ts-fb-ticks end 0 pins)) prior)))
 :hints (("Goal" :use (
      (:instance ts-service-an-accepted-live-step-establishes-the-pre-scoring-control-history
         (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
      ts-wire-the-whole-live-accepted-request-supplies-the-serial-controls-through-commit)
   :in-theory (theory 'minimal-theory)
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-service-core-idle-p (busy phase)
 (and (equal busy 0) (equal phase 0)))

(defun ts-service-core-completion-p (phase row)
 (and (equal phase 9) (equal row 511)))

(defun ts-service-model-core-row (rst rx active complete token)
 (list rst rx (if active 1 0) (if complete 9 0) (if complete 511 0) (if complete token 0)))

(defun ts-service-canonical-core-row (row)
 (ts-service-model-core-row (nth 0 row) (nth 1 row)
    (not (ts-service-core-idle-p (nth 2 row) (nth 3 row)))
    (ts-service-core-completion-p (nth 3 row) (nth 4 row)) (nth 5 row)))

(defthmd ts-service-the-parser-needs-only-core-idleness-and-the-completion-marker
 (let* ((idle (ts-service-core-idle-p busy phase))
        (complete (ts-service-core-completion-p phase row))
        (old (ts-parser-edge-spec index op low high rx crc age length cached status
                           valid sending busy rst phase row))
        (new (ts-parser-edge-spec index op low high rx crc age length cached status
                           valid sending (if idle 0 1) rst (if complete 9 0) (if complete 511 0))))
   (equal old new))
 :hints (("Goal" :in-theory (union-theories '(ts-service-core-idle-p ts-service-core-completion-p
      ts-parser-edge-spec (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-reply-pair-uses-the-canonical-core-row
 (equal (ts-link-packet-reply (ts-link-packet-row (ts-service-canonical-core-row row) tx) byte regs)
        (ts-link-packet-reply (ts-link-packet-row row tx) byte regs))
 :hints (("Goal" :use (
    (:instance ts-service-the-parser-needs-only-core-idleness-and-the-completion-marker
        (index (nth 0 regs)) (op (nth 1 regs)) (low (nth 2 regs)) (high (nth 3 regs))
        (rx (if (integerp byte) byte 0)) (crc (nth 4 regs)) (age (nth 6 regs)) (length (nth 5 regs))
        (cached 0) (status 0) (valid (if (integerp byte) 1 0)) (sending (caar tx))
        (rst (nth 0 row)) (busy (nth 2 row)) (phase (nth 3 row)) (row (nth 4 row))))
   :in-theory (union-theories '(ts-link-reply-pair ts-link-packet-reply ts-link-packet-row ts-service-canonical-core-row
      ts-service-model-core-row nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-register-update-uses-the-canonical-core-row
 (equal (ts-packet-next-registers (ts-link-packet-row (ts-service-canonical-core-row row) tx) byte regs)
        (ts-packet-next-registers (ts-link-packet-row row tx) byte regs))
 :hints (("Goal" :use (
    (:instance ts-service-the-parser-needs-only-core-idleness-and-the-completion-marker
        (index (nth 0 regs)) (op (nth 1 regs)) (low (nth 2 regs)) (high (nth 3 regs))
        (rx (if (integerp byte) byte 0)) (crc (nth 4 regs)) (age (nth 6 regs)) (length (nth 5 regs))
        (cached 0) (status 0) (valid (if (integerp byte) 1 0)) (sending (caar tx))
        (rst (nth 0 row)) (busy (nth 2 row)) (phase (nth 3 row)) (row (nth 4 row))))
   :in-theory (union-theories '(ts-packet-next-registers ts-packet-model-next ts-link-packet-row
      ts-service-canonical-core-row ts-service-model-core-row nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-service-only-a-completion-can-reply-with-the-token-status
 (let* ((index (loghead 5 index)) (op (loghead 8 op)) (low (loghead 8 low)) (high (loghead 8 high))
        (rx (loghead 8 rx)) (crc (loghead 8 crc)) (age (loghead 14 age)) (length (loghead 8 length))
        (valid (loghead 1 valid)) (sending (loghead 1 sending)) (busy (loghead 1 busy)) (rst (loghead 1 rst))
        (phase (loghead 4 phase)) (row (loghead 9 row))
        (out (ts-parser-edge-spec index op low high rx crc age length 0 0 valid sending busy rst phase row)))
   (implies (equal (nth 9 out) #x81) (ts-service-core-completion-p phase row)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil)

(defun ts-service-binary-parser-inputs-p (row byte regs transmitter)
 (and (bitp (nth 0 row)) (bitp (nth 1 row)) (bitp (nth 2 row))
      (unsigned-byte-p 4 (nth 3 row)) (unsigned-byte-p 9 (nth 4 row))
      (or (not (integerp byte)) (unsigned-byte-p 8 byte))
      (bitp (caar transmitter))
      (unsigned-byte-p 5 (nth 0 regs)) (unsigned-byte-p 8 (nth 1 regs))
      (unsigned-byte-p 8 (nth 2 regs)) (unsigned-byte-p 8 (nth 3 regs))
      (unsigned-byte-p 8 (nth 4 regs)) (unsigned-byte-p 8 (nth 5 regs))
      (unsigned-byte-p 14 (nth 6 regs))))

(defthmd ts-service-the-transmitter-only-uses-the-token-on-a-completed-step
 (implies (and (ts-service-binary-parser-inputs-p row byte regs transmitter)
               (equal (cadr (ts-link-packet-reply (ts-link-packet-row row transmitter) byte regs)) #x81))
   (ts-service-core-completion-p (nth 3 row) (nth 4 row)))
 :hints (("Goal" :use (
    (:instance ts-service-only-a-completion-can-reply-with-the-token-status
        (index (nth 0 regs)) (op (nth 1 regs)) (low (nth 2 regs)) (high (nth 3 regs))
        (rx (if (integerp byte) byte 0)) (crc (nth 4 regs)) (age (nth 6 regs)) (length (nth 5 regs))
        (valid (if (integerp byte) 1 0)) (sending (caar transmitter))
        (rst (nth 0 row)) (busy (nth 2 row)) (phase (nth 3 row)) (row (nth 4 row))))
   :in-theory (union-theories '(ts-link-reply-pair ts-link-packet-reply ts-link-packet-row
      ts-service-binary-parser-inputs-p bitp acl2::loghead-identity nth car-cons cdr-cons
      (:e unsigned-byte-p) (:e loghead) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-first-and-second-list-elements-are-its-pin-values
 (and (equal (nth 0 xs) (car xs))
      (equal (nth 1 xs) (cadr xs)))
 :hints (("Goal" :in-theory (enable nth)))))

(defthmd ts-service-the-protocol-step-uses-only-idleness-the-completion-marker-and-its-token
 (implies (ts-service-binary-parser-inputs-p row (nth 6 receiver) regs transmitter)
   (equal (ts-link-software-state-after (ts-service-canonical-core-row row) receiver regs transmitter)
          (ts-link-software-state-after row receiver regs transmitter)))
 :hints (("Goal" :use (
     (:instance ts-service-first-and-second-list-elements-are-its-pin-values (xs row))
     (:instance ts-service-the-reply-pair-uses-the-canonical-core-row (byte (nth 6 receiver)) (tx transmitter))
     (:instance ts-service-the-register-update-uses-the-canonical-core-row (byte (nth 6 receiver)) (tx transmitter))
     (:instance ts-service-the-transmitter-only-uses-the-token-on-a-completed-step (byte (nth 6 receiver))))
   :in-theory (union-theories '(ts-link-software-state-after ts-link-command-events ts-link-reply-events
      ts-link-response-data ts-service-canonical-core-row ts-service-model-core-row
      ts-service-binary-parser-inputs-p bitp nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal) (:e bitp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-fitted-parser-and-core-supply-binary-interface-values
 (let* ((rst (caar pins)) (rx (cadar pins))
        (env (ts-row-edge-env rst rx prior)) (row (ts-link-core-row rst rx env)))
   (implies (and (consp pins) (ts-link-core-history-p pins prior)
                 (ts-link-agreement-p pins prior receiver regs transmitter))
     (ts-service-binary-parser-inputs-p row (nth 6 receiver) regs transmitter)))
 :hints (("Goal" :expand ((ts-link-core-history-p pins prior))
   :use ((:instance ts-uart-reference-byte-is-present-on-the-valid-clock (s (s14-fitted-receiver-view prior))))
   :in-theory (union-theories '(ts-link-agreement-p ts-service-binary-parser-inputs-p ts-link-core-inputs-p
      ts-link-core-row ts-packet-model-state ts-parser-registers-defined-p ts-link-transmitter-typed-p ts-tx-view
      ts-product-clock-defined-operands-p ts-uart-known-bits-have-width-one s14-rxp s14-rx-widths
      svexlist-eval endp nth car-cons cdr-cons (:e ts-parser-register-fields) (:e ts-parser-register-forms)
      (:e ts-tx-fields-at) (:e append) (:e zp) (:e consp) (:e endp) (:e natp) (:e nfix)
      (:e binary-+) (:e equal) (:e cons) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-qualified-fitted-edge-matches-the-canonical-protocol-step
 (let* ((rst (caar pins)) (rx (cadar pins))
        (env (ts-row-edge-env rst rx prior))
        (row (ts-service-canonical-core-row (ts-link-core-row rst rx env)))
        (next (ts-link-software-state-after row receiver regs transmitter)))
   (implies (and (consp pins) (ts-link-core-history-p pins prior)
                 (ts-link-agreement-p pins prior receiver regs transmitter))
     (and (ts-link-agreement-p (cdr pins) (ts-row-state-after prior (car pins)) (car next) (cadr next) (caddr next))
          (equal (ts-tx-pad-sample prior (car pins)) (s14-wire-level (caddr next))))))
 :hints (("Goal" :use (
      ts-service-the-fitted-parser-and-core-supply-binary-interface-values
      (:instance ts-service-the-protocol-step-uses-only-idleness-the-completion-marker-and-its-token
         (row (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior))))
      ts-link-software-step-matches-the-fitted-wire-and-next-state)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
