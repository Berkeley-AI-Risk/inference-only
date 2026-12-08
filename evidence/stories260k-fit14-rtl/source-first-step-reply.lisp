(in-package "SV")

(include-book "source-first-step-uart" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Check the physical dispatch contacts while sending with core busy low.

(defconst *s260-draining-quiet-pins* '("clear" "append_ok" "start" "done" "respond" "response_token"))

(defund s260-draining-source-test ()
  (b* ((expressions (s260-specialize-expressions
                      (s260-port-rhses '("sending" "busy") (s260-instrumented-ports))
                      '(("clk" . 0) ("rst_n" . 1))))
       (all (s260-exact-word-tests expressions '(1 0))))
    (svex-call 'bitand (list 1 all))))

(defund s260-draining-control-expressions ()
  (b* ((table (s260-instrumented-ports)) (next (car (s260-machine)))
       (pre (s260-port-rhses *s260-draining-quiet-pins* table))
       (post (s260-raised-expressions (s260-port-rhses '("busy") table) next)))
    (s260-specialize-expressions (append pre post) '(("clk" . 0) ("rst_n" . 1)))))

(make-event (s260-lrat-equality-event '*s260-draining-controls-lrat*
  (svex-rewrite-top (s260-when-words-match (s260-draining-source-test)
                                        (s260-draining-control-expressions) '(0 0 0 0 0 0 0))) -1))

(defthmd s260-checked-that-no-command-is-issued-while-a-reply-is-draining
  (and (s260-checked-equality-p (svex-rewrite-top (s260-when-words-match
           (s260-draining-source-test) (s260-draining-control-expressions) '(0 0 0 0 0 0 0)))
                              -1 *s260-draining-controls-lrat*)
       (s260-projected-paths-known-p '("sending" "busy") (s260-instrumented-ports))
       (s260-projected-paths-known-p *s260-draining-quiet-pins* (s260-instrumented-ports)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-checked-equality-p) (:e svex-rewrite-top)
                                             (:e s260-when-words-match) (:e s260-draining-source-test)
                                             (:e s260-draining-control-expressions) (:e s260-projected-paths-known-p)
                                             (:e s260-instrumented-ports) (:e s260-machine) (:e equal))
                                            (theory 'minimal-theory)))))

; Read the checked contacts from the actual service edge.

(defthmd s260-draining-test-follows-sending-and-busy
  (b* ((sample (svex-alist-eval (s260-instrumented-ports) env))
       (pins (s260-port-values '("sending" "busy") sample)))
    (implies (and (s260-binding-agrees-p '(("clk" . 0) ("rst_n" . 1)) env)
                  (equal pins '(1 0)))
             (equal (svex-eval (s260-draining-source-test) env) 1)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exact-word-tests-denote
                   (words '(1 0))
                   (xs (s260-specialize-expressions (s260-port-rhses '("sending" "busy") (s260-instrumented-ports))
                                                    '(("clk" . 0) ("rst_n" . 1))))))
           :in-theory (union-theories '(s260-draining-source-test s260-specialized-expressions-denote
                                       s260-projected-expressions-denote
                                       (:e s260-projected-paths-known-p) (:e s260-instrumented-ports)
                                       s260-literal-word-evaluates svex-apply svex-eval-of-svex-call
                                       svexlist-eval-of-cons svexlist-eval-nil (:e 4vec-bitand) (:e fnsym-fix) (:e 4veclist-fix) (:e 4veclist-nth-safe) (:e 4vec-fix)
                                       (:e integer-listp) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm s260-split-quiet-draining-ports
  (implies (and (true-listp a) (equal (len a) 6) (equal (append a b) '(0 0 0 0 0 0 0)))
           (and (equal a '(0 0 0 0 0 0)) (equal b '(0))))
  :hints (("Goal" :do-not-induct t
           :expand ((len a) (len (cdr a)) (len (cddr a)) (len (cdddr a)) (len (cddddr a))
                    (len (cdr (cddddr a))) (len (cddr (cddddr a)))
                    (append a b) (append (cdr a) b) (append (cddr a) b)
                    (append (cdddr a) b) (append (cddddr a) b)
                    (append (cdr (cddddr a)) b) (append (cddr (cddddr a)) b))))
  :rule-classes nil)

(defthmd s260-draining-port-values-are-quiet-on-the-service-edge
  (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (equal (s260-port-values '("sending" "busy") pre) '(1 0)))
             (and (equal (s260-port-values *s260-draining-quiet-pins* pre) '(0 0 0 0 0 0))
                  (equal (s260-port-values '("busy") post) '(0)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-checked-that-no-command-is-issued-while-a-reply-is-draining
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-draining-test-follows-sending-and-busy (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-certified-port-values
                   (test (s260-draining-source-test)) (lhs (s260-draining-control-expressions))
                   (rhs '(0 0 0 0 0 0 0)) (env (s260-driving-env prior 0 1 rx fixed))
                   (proof *s260-draining-controls-lrat*))
                 (:instance s260-split-quiet-draining-ports
                   (a (s260-port-values *s260-draining-quiet-pins*
                        (svex-alist-eval (s260-instrumented-ports) (s260-driving-env prior 0 1 rx fixed))))
                   (b (s260-port-values '("busy")
                        (svex-alist-eval (s260-instrumented-ports)
                          (s260-driving-env
                            (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 1 rx fixed))
                            1 1 rx fixed))))))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) (:e binary-+)
                                       s260-draining-control-expressions s260-specialized-expressions-denote
                                       svexlist-eval-of-append s260-raised-expressions-denote
                                       s260-projected-expressions-denote s260-port-words-shape
                                       (:e s260-projected-paths-known-p) (:e s260-instrumented-ports)
                                       s260-bit-pins-are-four-state (:e 4vec-p) (:e bitp) (:e consp) (:e integer-listp)
                                       (:e equal) (:e len) (:e car) (:e cdr) endp atom
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; An inactive response request leaves its metadata unused.

(fgl::def-fgl-thm s260-transmitter-step-ignores-the-inactive-response-fields
  (b* ((s (list (list sending idx stored-kind low high crc) unit)))
    (equal (s14-transmit-step s 1 0 kind tok)
           (s14-transmit-step s 1 0 0 0)))
  :rule-classes nil)

; A released reply clock advances the transmitter and keeps core busy low.

(defthmd s260-an-active-transmitter-ignores-the-inactive-response-fields
  (implies (and (s14-ghost-agrees s g) (s14-ghost-view g))
           (equal (s14-transmit-step s 1 0 kind tok) (s14-transmit-step s 1 0 0 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-transmitter-step-ignores-the-inactive-response-fields
                   (sending (caar s)) (idx (cadar s)) (stored-kind (caddar s)) (low (cadddr (car s)))
                   (high (car (cddddr (car s)))) (crc (cadr (cddddr (car s)))) (unit (cadr s))))
           :in-theory (union-theories '(s14-ghost-agrees s14-ghost-view s14-ghost-frame s14-frame-state
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-busy-alias-on-the-high-phase
  (b* ((post (mv-nth 2 (s260-instrumented-rise prior pins fixed))))
    (equal (s260-pin "busy" post) (s260-core-pin "busy" post)))
  :hints (("Goal" :in-theory (union-theories '(s260-core-pin s260-busy-alias-after-evaluation s260-instrumented-rise
                                              mv-nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                             (theory 'minimal-theory)))))

(defthmd s260-core-busy-is-the-first-cursor-field
  (equal (s260-core-pin "busy" sample) (car (s260-port-values (s260-cursor-outputs t) sample)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin s260-cursor-outputs))))

(defthmd s260-sending-is-the-first-serializer-field
  (equal (s260-pin "sending" sample) (caar (s260-tx-sample sample)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-tx-sample s260-serial-output-paths))))

(defthmd s260-released-edge-samples-the-saved-busy-and-sending-bits
  (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (and (equal (s260-pin "busy" pre) (car (s260-saved-cursor prior fixed)))
         (equal (s260-pin "busy" post) (car (s260-saved-cursor next fixed)))
         (equal (s260-pin "sending" pre) (caar (s260-saved-transmitter prior fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-busy-alias-on-the-low-phase (pins (list 1 rx)))
                 (:instance s260-busy-alias-on-the-high-phase (pins (list 1 rx)))
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-carry-transmitter (pins (list 1 rx)))
                 (:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t)) (pins (list 1 rx)))
                 (:instance s260-original-groups-on-both-edges (paths (s260-serial-output-paths :serializer)) (pins (list 1 rx)))
                 (:instance s260-original-groups-on-both-edges (paths (s260-serial-output-paths :tx)) (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-busy-is-the-first-cursor-field s260-sending-is-the-first-serializer-field
                                       s260-same-service-state s260-tx-sample
                                       (:e s260-projected-paths-known-p) (:e s260-machine)
                                       (:e s260-cursor-outputs) (:e s260-serial-output-paths)
                                       (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-released-draining-edge-suppresses-respond-and-keeps-core-busy-low
  (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (equal (car (s260-saved-cursor prior fixed)) 0)
                  (s14-ghost-agrees (s260-saved-transmitter prior fixed) g) (s14-ghost-view g))
             (and (equal (s260-pin "respond" pre) 0)
                  (equal (car (s260-saved-cursor next fixed)) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-samples-the-saved-busy-and-sending-bits
                 s260-draining-port-values-are-quiet-on-the-service-edge
                 (:instance s260-reference-busy-iff-sending (s (s260-saved-transmitter prior fixed))))
           :in-theory (union-theories '(s260-port-values s260-pin cons-equal endp atom car-cons cdr-cons
                                       (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory)))))

(defthmd s260-busy-uart-without-a-request-advances-by-one-reference-clock
  (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed))
       (tr (s260-saved-transmitter prior fixed))
       (ghost (s260-next-reply-ghost tr g '(1 0 0 0))))
    (implies (and (bitp rx) (s14-ghost-agrees tr g) (s14-ghost-view g)
                  (equal (s260-pin "respond" pre) 0))
             (and (s14-ghost-agrees (s260-saved-transmitter next fixed) ghost)
                  (equal (s14-ghost-view ghost) (acl2::tp-tx-advance (s14-ghost-view g)))
                  (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin (s14-ghost-view ghost))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-response-step-on-source (pins (list 1 rx)))
                 (:instance s260-rst-pin-follows-input (pins (list 1 rx)))
                 (:instance s260-measured-command-fields (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-v2-response-advance (s (s260-saved-transmitter prior fixed)) (row '(1 0 0 0)))
                 (:instance s260-an-active-transmitter-ignores-the-inactive-response-fields
                   (s (s260-saved-transmitter prior fixed))
                   (kind (s260-pin "kind" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                   (tok (s260-pin "response_token" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
                 (:instance s260-same-command-contact (path "respond") (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "uart_tx") (pins (list 1 rx))))
           :in-theory (union-theories '(s260-same-service-state s260-tx-response-step s260-measured-command-fields
                                       s260-admissible-response-p s260-reference-response eql
                                       (:e s260-original-name-p) (:e bitp) (:e unsigned-byte-p) (:e equal)
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Completion leaves core busy low before the new reply drains.

(defthmd s260-running-edge-clears-core-busy-when-it-starts-a-reply
  (b* (((mv next pre &) (s260-service-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (acl2::tp-get :tx ref))
             (equal (car (s260-saved-cursor next fixed)) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair s260-first-run-done-at-pair
                 (:instance s260-reference-enqueues-no-bytes-before-commit (rx (cadr p)))
                 (:instance stories260k-rtl-running-clock-advances-the-reference-program-cursor-and-remaining-clock-count
                   (pins p)))
           :in-theory (union-theories '(s260-core-matches-running-model s260-bit-pins-are-four-state
                                       s14-b (:e equal) (:e 4vec-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-running-segment-with-a-reply-at-its-end-leaves-core-busy-low
  (b* ((after (s260-state-after-pins pins prior fixed))
       (ref (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
                  (acl2::tp-get :tx ref))
             (equal (car (s260-saved-cursor after fixed)) 0)))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-first-run-done-at-pair (p (car pins)))
                 (:instance s260-running-edge-clears-core-busy-when-it-starts-a-reply (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s)
                    (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
                    (s260-state-after-pins (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed)
                    (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(s260-same-service-state endp atom car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(s260-core-matches-running-model endp atom) (theory 'minimal-theory)))))

; The physical UART agrees on every clock with a reply pending.

(defund s260-draining-reply-agrees (prior fixed s g)
  (and (equal (car (s260-saved-cursor prior fixed)) 0)
       (s14-ghost-agrees (s260-saved-transmitter prior fixed) g)
       (equal (s14-ghost-view g) (acl2::tp-get :tx s))))

(defund s260-advance-draining-reply-ghost (g)
  (s260-next-reply-ghost nil g '(1 0 0 0)))

(defthmd s260-advance-active-reply-ghost-ignores-the-old-wire-state
  (implies (s14-ghost-view g)
           (equal (s260-next-reply-ghost tr g '(1 0 0 0))
                  (s260-advance-draining-reply-ghost g)))
  :hints (("Goal" :in-theory (union-theories '(s260-advance-draining-reply-ghost s260-next-reply-ghost
                                             s14-uart-ghost-next s14-ghost-view
                                             (:e s260-response-word) (:e logcar) (:e logbit)
                                             (:e loghead) (:e logtail) (:e equal))
                                            (theory 'minimal-theory)))))

(defthmd s260-reference-tx-advances-while-its-reply-is-pending
  (b* (((mv next effects commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (equal (car p) 1) (acl2::tp-get :tx s))
             (and (equal (acl2::tp-get :tx next) (acl2::tp-tx-advance (acl2::tp-get :tx s)))
                  (not effects) (not commit))))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-cycle s260-reference-get-after-set
                                             (:e equal) (:e eql) eql mv-nth (:e zp) (:e binary-+)
                                             car-cons cdr-cons)
                                            (theory 'minimal-theory)))))

(defthmd s260-a-released-physical-reply-clock-matches-the-reference-pin-and-transmitter
  (b* ((p (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge owner))))
    (implies (and (bitp rx) (s260-draining-reply-agrees prior fixed s g) (acl2::tp-get :tx s))
             (and (s260-draining-reply-agrees next fixed ref (s260-advance-draining-reply-ghost g))
                  (equal (car record) (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-draining-edge-suppresses-respond-and-keeps-core-busy-low
                 s260-busy-uart-without-a-request-advances-by-one-reference-clock
                 (:instance s260-reference-tx-advances-while-its-reply-is-pending (p (list 1 rx)))
                 (:instance s260-observed-record-reports-physical-tx
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))) (ghost owner))
                 (:instance s260-v2-pin-is-binary
                   (tx (acl2::tp-get :tx (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))))
           :in-theory (union-theories '(s260-draining-reply-agrees s260-advance-active-reply-ghost-ignores-the-old-wire-state
                                       s260-binary-pin-word-is-itself car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-pending-reply-refines-the-reference-on-a-released-pin-pair
  (b* (((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge owner))))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-draining-reply-agrees prior fixed s g) (acl2::tp-get :tx s))
             (and (s260-draining-reply-agrees next fixed ref (s260-advance-draining-reply-ghost g))
                  (equal (car record) (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref))))))))
  :hints (("Goal" :use (s260-binary-pin-is-a-pair
                        (:instance s260-a-released-physical-reply-clock-matches-the-reference-pin-and-transmitter (rx (cadr p))))
           :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))

(defun s260-reference-has-a-pending-reply-on-each-edge-p (pins edge rom s)
  (if (endp pins) t
    (b* (((mv next & &) (acl2::tp-cycle (car pins) edge rom s)))
      (and (acl2::tp-get :tx s)
           (s260-reference-has-a-pending-reply-on-each-edge-p (cdr pins) (1+ (nfix edge)) rom next)))))

(defun s260-pending-reply-drain-induct (pins prior fixed edge rom s g owner)
  (if (endp pins) (list prior fixed edge rom s g owner)
    (b* (((mv next pre post) (s260-instrumented-rise prior (car pins) fixed))
         ((mv ref & &) (acl2::tp-cycle (car pins) edge rom s))
         ((mv & owner1) (s260-observe-source-edge pre post edge owner)))
      (s260-pending-reply-drain-induct (cdr pins) next fixed (1+ (nfix edge)) rom ref
                                      (s260-advance-draining-reply-ghost g) owner1))))

(defun s260-draining-ghost-after-clocks (n g)
  (if (zp n) g
    (s260-draining-ghost-after-clocks (1- n) (s260-advance-draining-reply-ghost g))))

(defthm s260-every-released-clock-of-a-pending-reply-matches-the-reference
  (b* ((after (s260-state-after-pins pins prior fixed))
       (ref (s260-reference-after-pins pins edge rom s))
       (records (s260-observed-trace pins prior fixed edge owner)))
    (implies (and (natp edge) (acl2::tp-pins-p pins) (s260-released-inputs-p pins)
                  (s260-reference-has-a-pending-reply-on-each-edge-p pins edge rom s)
                  (s260-draining-reply-agrees prior fixed s g))
             (and (s260-draining-reply-agrees after fixed ref (s260-draining-ghost-after-clocks (len pins) g))
                  (equal (s260-record-tx-pins records) (s260-reference-tx-pins pins edge rom s)))))
  :hints (("Goal" :induct (s260-pending-reply-drain-induct pins prior fixed edge rom s g owner)
           :in-theory (union-theories '(s260-pending-reply-drain-induct endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-pending-reply-refines-the-reference-on-a-released-pin-pair (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-released-inputs-p pins)
                    (s260-reference-has-a-pending-reply-on-each-edge-p pins edge rom s)
                    (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
                    (s260-observed-trace pins prior fixed edge owner)
                    (s260-reference-tx-pins pins edge rom s)
                    (:free (a b) (s260-record-tx-pins (cons a b)))
                    (len pins) (:free (n gg) (s260-draining-ghost-after-clocks (+ 1 n) gg)))
           :in-theory (union-theories '(endp atom car-cons cdr-cons cons-equal len natp nfix zp
                                       (:type-prescription len) (:e equal) (:e <) (:e unary--)
                                       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
                                       unicity-of-0 fix (:e bitp) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
                    (s260-observed-trace pins prior fixed edge owner) (s260-reference-tx-pins pins edge rom s)
                    (len pins) (s260-draining-ghost-after-clocks 0 g))
           :in-theory (union-theories '(endp atom (:e s260-record-tx-pins) (:e zp)) (theory 'minimal-theory))))
  :rule-classes nil)

; Count the clocks until the framed reply is exhausted.

(defund s260-pending-reference-reply-well-formed-p (tx)
  (and (consp (car tx)) (true-listp (car tx)) (natp (cadr tx)) (<= (cadr tx) (* 10 acl2::*tp-bit-clocks*))))

(defun s260-clock-budget-for-queued-uart-bytes (bytes)
  (if (endp bytes) 0
    (+ (1+ (* 10 acl2::*tp-bit-clocks*)) (s260-clock-budget-for-queued-uart-bytes (cdr bytes)))))

(defthmd s260-queued-uart-byte-budget-is-natural
  (natp (s260-clock-budget-for-queued-uart-bytes bytes))
  :hints (("Goal" :induct (s260-clock-budget-for-queued-uart-bytes bytes)
           :in-theory (enable s260-clock-budget-for-queued-uart-bytes natp)))
  :rule-classes (:rewrite :type-prescription))

(defund s260-outstanding-reference-reply-clocks (tx)
  (if (consp (car tx))
      (+ (- (1+ (* 10 acl2::*tp-bit-clocks*)) (nfix (cadr tx)))
         (s260-clock-budget-for-queued-uart-bytes (cdar tx)))
    0))

(defthmd s260-pending-reply-has-positive-clocks-left
  (implies (s260-pending-reference-reply-well-formed-p tx)
           (and (posp (s260-outstanding-reference-reply-clocks tx)) (natp (s260-outstanding-reference-reply-clocks tx))))
  :hints (("Goal" :in-theory (enable s260-pending-reference-reply-well-formed-p s260-outstanding-reference-reply-clocks
                              s260-queued-uart-byte-budget-is-natural posp natp))))

(defthmd s260-reference-reply-progress-exactly-consumes-one-clock
  (let ((next (acl2::tp-tx-advance tx)))
    (implies (s260-pending-reference-reply-well-formed-p tx)
             (and (or (not next) (s260-pending-reference-reply-well-formed-p next))
                  (equal (s260-outstanding-reference-reply-clocks next) (1- (s260-outstanding-reference-reply-clocks tx))))))
  :hints (("Goal" :cases ((consp (cdar tx)))
           :in-theory (enable s260-pending-reference-reply-well-formed-p s260-outstanding-reference-reply-clocks
                              acl2::tp-tx-advance natp nfix))
          (and stable-under-simplificationp
               '(:expand ((s260-clock-budget-for-queued-uart-bytes (cdar tx)))
                 :in-theory (enable s260-clock-budget-for-queued-uart-bytes)))))

(defthmd s260-exhausted-well-formed-reference-reply-is-empty
  (implies (or (not tx) (s260-pending-reference-reply-well-formed-p tx))
           (iff (equal (s260-outstanding-reference-reply-clocks tx) 0) (not tx)))
  :hints (("Goal" :use (s260-pending-reply-has-positive-clocks-left)
           :expand ((s260-outstanding-reference-reply-clocks tx))
           :in-theory (union-theories '(s260-pending-reference-reply-well-formed-p posp
                                       (:e consp) (:e car) (:e equal) (:e <)
                                       (:e s260-outstanding-reference-reply-clocks))
                                      (theory 'minimal-theory)))))

(defthm s260-the-reference-counts-all-and-only-reply-clocks
  (b* ((tx (acl2::tp-get :tx s)) (ref (s260-reference-after-pins pins edge rom s))
       (pending (acl2::tp-get :tx ref)))
    (implies (and (or (not tx) (s260-pending-reference-reply-well-formed-p tx))
                  (s260-released-inputs-p pins) (<= (len pins) (s260-outstanding-reference-reply-clocks tx)))
             (and (s260-reference-has-a-pending-reply-on-each-edge-p pins edge rom s)
                  (or (not pending) (s260-pending-reference-reply-well-formed-p pending))
                  (equal (s260-outstanding-reference-reply-clocks pending)
                         (- (s260-outstanding-reference-reply-clocks tx) (len pins))))))
  :hints (("Goal" :induct (s260-reference-after-pins pins edge rom s)
           :in-theory (e/d (s260-reference-after-pins s260-reference-has-a-pending-reply-on-each-edge-p
                             s260-released-inputs-p len endp atom)
                            (acl2::tp-cycle acl2::tp-get acl2::tp-tx-advance)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-reference-tx-advances-while-its-reply-is-pending (p (car pins)))
                 (:instance s260-reference-reply-progress-exactly-consumes-one-clock (tx (acl2::tp-get :tx s)))
                 (:instance s260-nonempty-pin-count-positive (a pins)))
           :in-theory (e/d ((:e s260-outstanding-reference-reply-clocks) len)
                            (acl2::tp-cycle acl2::tp-get acl2::tp-tx-advance
                             s260-outstanding-reference-reply-clocks s260-pending-reference-reply-well-formed-p))))
  :rule-classes nil)

(defthmd s260-a-new-inference-reply-needs-11705-more-clocks
  (let ((tx (list (acl2::tp-frame 90 129 tok) 0)))
    (and (s260-pending-reference-reply-well-formed-p tx)
         (equal (s260-outstanding-reference-reply-clocks tx) 11705)))
  :hints (("Goal" :in-theory (e/d (s260-pending-reference-reply-well-formed-p s260-outstanding-reference-reply-clocks
                                   acl2::tp-frame s260-clock-budget-for-queued-uart-bytes true-listp)
                                 (acl2::tp-crc acl2::tp-crc-bits floor mod)))))

; A completed first STEP supplies the initial transmitter relation.

(defthmd s260-at-the-reply-launch-clock-the-reference-has-a-full-frame-to-send
  (b* (((mv next & &) (acl2::tp-cycle p edge rom s)) (tx (acl2::tp-get :tx next)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-core-matches-running-model prior fixed s rom) (not (s260-reference-cancel-p s)) tx)
             (and (s260-pending-reference-reply-well-formed-p tx)
                  (equal (s260-outstanding-reference-reply-clocks tx) 11705))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair s260-reference-cancel-means-the-parser-issued-clear
                 s260-aligned-engine-has-a-plan
                 (:instance s260-reference-running-serial-fields (rx (cadr p)))
                 (:instance s260-a-new-inference-reply-needs-11705-more-clocks
                   (tok (cadr (mv-nth 2 (acl2::tp-cycle p edge rom s))))))
           :in-theory (union-theories '(s260-core-matches-running-model (:e equal) (:e bitp))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-running-segment-with-a-reply-at-its-end-has-a-complete-frame-to-send
  (b* ((ref (s260-reference-after-pins pins edge rom s))
       (tx (acl2::tp-get :tx ref)))
    (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
                  tx)
             (and (s260-pending-reference-reply-well-formed-p tx)
                  (equal (s260-outstanding-reference-reply-clocks tx) 11705))))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-first-run-done-at-pair (p (car pins)))
                 (:instance s260-at-the-reply-launch-clock-the-reference-has-a-full-frame-to-send
                   (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s) (s260-reference-after-pins pins edge rom s)
                    (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(s260-same-service-state endp atom car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(s260-core-matches-running-model endp atom) (theory 'minimal-theory)))))

(defthmd s260-uninterrupted-first-step-completion-establishes-the-reply-draining-invariant
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed)) (ref (s260-reference-after-pins segment origin rom running))
       (g (s260-compute-ghost-after-pins segment launched fixed origin rom running nil))
       (tx (acl2::tp-get :tx ref)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-uninterrupted-running-input-p segment launched fixed origin rom running) tx)
             (and (natp origin) (s260-draining-reply-agrees after fixed ref g)
                  (s260-pending-reference-reply-well-formed-p tx)
                  (equal (s260-outstanding-reference-reply-clocks tx) 11705))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry s260-first-run-matches-without-assumed-retirements
                 s260-first-step-running-uart-contacts-agree-throughout
                 (:instance s260-a-running-segment-with-a-reply-at-its-end-leaves-core-busy-low
                   (pins segment) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-running-segment-with-a-reply-at-its-end-has-a-complete-frame-to-send
                   (pins segment) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance stories260k-rtl-running-uart-history-needs-only-the-core-completion-and-winner-interface
                   (pins segment) (prior launched) (edge origin) (owner 0)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running) (g nil)))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p
                                       s260-draining-reply-agrees s260-matched-serial-state)
                                      (theory 'minimal-theory)))))

; Connect the entire completion reply to the original reset and STEP history.

(defthmd s260-a-well-formed-pending-reply-drains-on-its-counted-released-clocks
  (b* ((after (s260-state-after-pins pins prior fixed))
       (ref (s260-reference-after-pins pins edge rom s))
       (records (s260-observed-trace pins prior fixed edge owner))
       (tx (acl2::tp-get :tx s)) (budget (s260-outstanding-reference-reply-clocks tx)))
    (implies (and (natp edge) (acl2::tp-pins-p pins) (s260-released-inputs-p pins)
                  (s260-pending-reference-reply-well-formed-p tx) (<= (len pins) budget)
                  (s260-draining-reply-agrees prior fixed s g))
             (and (equal (s260-record-tx-pins records) (s260-reference-tx-pins pins edge rom s))
                  (implies (equal (len pins) budget)
                           (and (not (acl2::tp-get :tx ref))
                                (s14-idle-transmitterp (s260-saved-transmitter after fixed)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-reference-counts-all-and-only-reply-clocks
                 s260-every-released-clock-of-a-pending-reply-matches-the-reference
                 (:instance s260-exhausted-well-formed-reference-reply-is-empty
                   (tx (acl2::tp-get :tx (s260-reference-after-pins pins edge rom s))))
                 (:instance s260-empty-serializer-view-is-idle
                   (s (s260-saved-transmitter (s260-state-after-pins pins prior fixed) fixed))
                   (g (s260-draining-ghost-after-clocks (len pins) g))))
           :in-theory (union-theories '(s260-draining-reply-agrees s260-pending-reference-reply-well-formed-p
                                       unicity-of-0 fix (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-completion-sends-the-entire-reply-on-released-clocks
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins compute launched fixed))
       (ref (s260-reference-after-pins compute origin rom running))
       (edge (+ origin (len compute)))
       (ending (s260-state-after-pins reply after fixed))
       (final (s260-reference-after-pins reply edge rom ref))
       (records (s260-observed-trace reply after fixed edge owner)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-uninterrupted-running-input-p compute launched fixed origin rom running)
                  (acl2::tp-get :tx ref)
                  (acl2::tp-pins-p reply) (s260-released-inputs-p reply) (<= (len reply) 11705))
             (and (equal (s260-record-tx-pins records) (s260-reference-tx-pins reply edge rom ref))
                  (implies (equal (len reply) 11705)
                           (and (not (acl2::tp-get :tx final))
                                (s14-idle-transmitterp (s260-saved-transmitter ending fixed)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-uninterrupted-first-step-completion-establishes-the-reply-draining-invariant
                   (segment compute))
                 (:instance s260-a-well-formed-pending-reply-drains-on-its-counted-released-clocks
                   (pins reply) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins compute launched (s260-source-configuration)))
                   (s (s260-reference-after-pins compute origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins compute launched (s260-source-configuration)
                                                     origin (s260-trained-tensors) running nil))
                   (edge (+ origin (len compute)))))
           :in-theory (union-theories '(natp (:type-prescription len) (:e equal))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-entire-uart-reply-after-uninterrupted-first-step-completion-matches-the-reference
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (after (s260-state-after-pins compute launched fixed))
       (ref (s260-reference-after-pins compute origin rom running))
       (edge (+ origin (len compute)))
       (ending (s260-state-after-pins reply after fixed))
       (final (s260-reference-after-pins reply edge rom ref))
       (records (s260-observed-trace reply after fixed edge nil)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (acl2::tp-pins-p compute) (s260-released-before-clear-p compute launched fixed)
                  (s260-model-without-cancel compute origin rom running)
                  (s260-reference-run-active-before-each-pin-p compute origin rom running)
                  (acl2::tp-get :tx ref)
                  (acl2::tp-pins-p reply) (s260-released-inputs-p reply) (<= (len reply) 11705))
             (and (equal (s260-record-tx-pins records) (s260-reference-tx-pins reply edge rom ref))
                  (implies (equal (len reply) 11705)
                           (and (not (acl2::tp-get :tx final))
                                (s14-idle-transmitterp (s260-saved-transmitter ending fixed)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-completion-sends-the-entire-reply-on-released-clocks
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history)))) (owner nil)))
           :in-theory (union-theories '(s260-first-run-origin-p s260-uninterrupted-running-input-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
