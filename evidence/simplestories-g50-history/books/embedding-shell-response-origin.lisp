(in-package "SV")

(include-book "embedding-reader-service-response" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Observe the producer and the consumer of the same response handshake.
(defsvtv$ fq468-shell-response-origin-sample :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_private_ddr_arbiter.terminal_now" terminal :cond term-test :output terminal-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_count_q" count :cond count-test :output count-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_read_pointer_q" read-ptr :cond rp-test :output read-ptr-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_fifo_q" owners :cond owners-test :output owners-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_valid_i" response :cond resp-test :output response-seen)
    ("u_machine.u_machine.u_shell_model_response_queue.in_ready_o" fifo-ready :cond ready-test :output fifo-ready-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_fault_i" fault :cond fault-test :output fault-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_data_i" word :cond word-test :output word-seen))
   :outputs
   (("u_machine.u_machine.u_shell_model_response_queue.in_valid_i" fifo-valid)
    ("u_machine.u_machine.u_shell_model_response_queue.in_write_i" fifo-fault)
    ("u_machine.u_machine.u_shell_model_response_queue.in_data_i" fifo-data)
    ("u_machine.u_auth.response_fire" retire)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-shell-response-origin-sample-data)
 (make-event
  '(def-svtv-refinement fq468-shell-response-origin-sample fq468-shell-response-origin-sample-data
    :svtv-spec fq468-shell-response-origin-sample-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-response-valid-algebra
    :svtv fq468-shell-response-origin-sample :svtv-spec fq468-shell-response-origin-sample-spec
    :input-vars () :spec-override-vars () :override-vars (terminal count read-ptr owners response)
    :unsigned-byte-hyps t :output-vars (fifo-valid)
    :concl (equal fifo-valid (if (or (equal terminal 1) (equal count 0) (logbitp read-ptr owners)) 0 response))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-response-valid-selects-the-nonterminal-shell-owner
    :svtv-spec-thmname fq468-shell-response-valid-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-response-origin-algebra
    :svtv fq468-shell-response-origin-sample :svtv-spec fq468-shell-response-origin-sample-spec
    :input-vars () :spec-override-vars ()
    :override-vars (terminal count read-ptr owners response fifo-ready fault word)
    :unsigned-byte-hyps t :output-vars (fifo-fault fifo-data retire)
    :hyp (and (equal terminal 0) (not (equal count 0)) (not (logbitp read-ptr owners))
              (equal response 1) (equal fifo-ready 1))
    :concl (and (equal retire 1) (equal fifo-fault fault) (equal fifo-data word))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-valid-and-ready-come-from-an-accepted-owned-model-response
    :svtv-spec-thmname fq468-shell-response-origin-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-shell-response-origin-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-shell-response-origin-sample-fsm-output-map))) (nth k outs)))

(defund fq468-shell-response-origin-clock (k envs outs)
  (and (fq468-clock (fq468-shell-response-origin-sample-fsm-constraints) k envs outs)
       (fq468-clock (fq468-model-arbiter-edge-fsm-constraints) k envs outs)
       (fq468-q2-live-clock :response k envs outs)
       (fq468-q2-physical-ring-ok :response k outs)
       (unsigned-byte-p 1 (fq468-shell-response-origin-pin 'terminal-seen k outs))
       (unsigned-byte-p 5 (fq468-shell-response-origin-pin 'count-seen k outs))
       (unsigned-byte-p 4 (fq468-shell-response-origin-pin 'read-ptr-seen k outs))
       (unsigned-byte-p 16 (fq468-shell-response-origin-pin 'owners-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-response-origin-pin 'response-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-response-origin-pin 'fault-seen k outs))
       (unsigned-byte-p 256 (fq468-shell-response-origin-pin 'word-seen k outs))))

(local (defthm fq468-shell-response-origin-first-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-shell-response-origin-clock-has-an-unforced-low-sample
  (implies (fq468-shell-response-origin-clock k envs outs)
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal"
           :use fq468-shell-response-origin-first-sample-has-no-overrides
           :in-theory (e/d (fq468-shell-response-origin-clock fq468-clock)
                           ((:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-shell-response-origin-pin
                            nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-shell-reader-reply-clock-has-an-unforced-low-sample
  (implies (fq468-embedding-reader-reply-clock k envs outs)
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal"
           :use fq468-shell-response-origin-first-sample-has-no-overrides
           :in-theory (e/d (fq468-embedding-reader-reply-clock fq468-clock)
                           ((:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            fq468-embedding-memory-pin nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-shell-response-origin-low-sample-extends-to-the-clock-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-shell-response-origin-observers-share-the-carrying-nets
  (let ((origin (fq468-shell-response-origin-sample-fsm-output-map))
        (fifo (fq468-rsp-queue-edge-fsm-output-map))
        (arbiter (fq468-model-arbiter-edge-fsm-output-map))
        (owner (fq468-model-owner-edge-fsm-output-map))
        (auth (fq468-auth-service-edge-fsm-output-map))
        (control (fq468-auth-queue-control-fsm-output-map)))
    (and (equal (cadr (hons-get 'fifo-valid origin)) (cadr (hons-get 'valid-seen fifo)))
         (equal (cadr (hons-get 'fifo-ready-seen origin)) (cadr (hons-get 'in-ready fifo)))
         (equal (cadr (hons-get 'fifo-ready-seen origin)) (cadr (hons-get 'shell-ready-seen arbiter)))
         (equal (cadr (hons-get 'fifo-fault origin)) (cadr (hons-get 'fault-seen fifo)))
         (equal (cadr (hons-get 'fifo-data origin)) (cadr (hons-get 'word-seen fifo)))
         (equal (cadr (hons-get 'terminal-seen origin)) (cadr (hons-get 'terminal-seen arbiter)))
         (equal (cadr (hons-get 'read-ptr-seen origin)) (cadr (hons-get 'read-seen owner)))
         (equal (cadr (hons-get 'owners-seen origin)) (cadr (hons-get 'owners-seen owner)))
         (equal (cadr (hons-get 'response-seen origin)) (cadr (hons-get 'response auth)))
         (equal (cadr (hons-get 'word-seen origin)) (cadr (hons-get 'response-data auth)))
         (equal (cadr (hons-get 'fault-seen origin)) (cadr (hons-get 'response-fault auth)))
         (equal (cadr (hons-get 'retire origin)) (cadr (hons-get 'retire-seen control)))))
  :hints (("Goal" :in-theory (enable fq468-shell-response-origin-sample-fsm-output-map fq468-rsp-queue-edge-fsm-output-map
                                    fq468-model-arbiter-edge-fsm-output-map fq468-auth-service-edge-fsm-output-map
                                    fq468-auth-queue-control-fsm-output-map fq468-model-owner-edge-fsm-output-map)))
  :rule-classes nil))

(local (defthm fq468-g50-shell-response-push-establishes-fifo-ready-and-valid
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-q2-live-clock :response k envs outs)
                  (fq468-q2-physical-ring-ok :response k outs)
                  (equal (fq468-q2-pin :response 'push-seen k outs) 1))
             (and (unsigned-byte-p 2 (fq468-q2-pin :response 'count-seen k outs))
                  (< (fq468-q2-pin :response 'count-seen k outs) 2)
                  (equal (fq468-q2-pin :response 'valid-seen k outs) 1)
                  (equal (fq468-q2-pin :response 'in-ready k outs) 1))))
  :hints (("Goal"
           :use (fq468-shell-response-origin-low-sample-extends-to-the-clock-indices
                 (:instance fq468-q2-physical-control-step (kind :response))
                 (:instance fq468-g50-rsp-queue-control-step (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-q2-live-clock fq468-q2-reset-samples fq468-q2-constraints fq468-q2-physical-ring-ok
                            fq468-q2-ring-ok fq468-q2-pin fq468-q2-map fq468-q2-push fq468-clock fq468-outputs
                            fq468-rsp-queue-edge-fsm-output-map unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            fq468-q2-defined-record fq468-q2-incoming lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-shell-response-origin-cleared-bit-is-zero
  (implies (unsigned-byte-p 1 bit)
           (equal bit (if (equal bit 1) 1 0)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defthm fq468-g50-a-shell-response-push-comes-from-the-same-authenticated-retirement
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-shell-response-origin-clock k envs outs)
                  (equal (fq468-q2-pin :response 'push-seen k outs) 1))
             (and (fq468-shell-service-response-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'retire-seen k outs) 1)
                  (not (logbitp (fq468-owner-pin 'read-seen k outs)
                                (fq468-owner-pin 'owners-seen k outs)))
                  (equal (fq468-q2-incoming :response k outs)
                         (cons (fq468-model-service-pin 'response-fault k outs)
                               (fq468-model-service-pin 'response-data k outs))))))
  :hints (("Goal"
           :use ((:instance fq468-shell-response-origin-clock-has-an-unforced-low-sample
                   (outs (fq468-outputs envs initst)))
                 fq468-shell-response-origin-observers-share-the-carrying-nets
                 fq468-g50-shell-response-push-establishes-fifo-ready-and-valid
                 (:instance fq468-shell-response-origin-cleared-bit-is-zero
                   (bit (fq468-shell-response-origin-pin 'terminal-seen k (fq468-outputs envs initst))))
                 (:instance fq468-g50-shell-response-valid-selects-the-nonterminal-shell-owner (base-cycle k))
                 (:instance fq468-g50-shell-valid-and-ready-come-from-an-accepted-owned-model-response (base-cycle k)))
           :in-theory (e/d (fq468-shell-response-origin-clock fq468-shell-response-origin-pin fq468-shell-service-response-clock
                            fq468-q2-pin fq468-q2-incoming fq468-q2-map fq468-model-arbiter-pin fq468-model-service-pin
                            fq468-auth-queue-control-pin fq468-owner-pin fq468-outputs fq468-clock fq468-shell-response-origin-sample-fsm-output-map
                            fq468-rsp-queue-edge-fsm-output-map fq468-model-arbiter-edge-fsm-output-map
                            fq468-auth-service-edge-fsm-output-map fq468-auth-queue-control-fsm-output-map
                            fq468-model-owner-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take logbitp
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            fq468-q2-live-clock fq468-q2-physical-ring-ok unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-shell-response-and-reader-probes-observe-the-same-fifo
  (let ((fifo (fq468-rsp-queue-edge-fsm-output-map))
        (reader (fq468-embedding-memory-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'out-valid fifo)) (cadr (hons-get 'queue-valid-seen reader)))
         (equal (cadr (hons-get 'ready-seen fifo)) (cadr (hons-get 'queue-rsp-ready reader)))
         (equal (cadr (hons-get 'fault-out fifo)) (cadr (hons-get 'reader-fault reader)))
         (equal (cadr (hons-get 'word-out fifo)) (cadr (hons-get 'reader-data reader)))))
  :hints (("Goal" :in-theory (enable fq468-rsp-queue-edge-fsm-output-map fq468-embedding-memory-edge-fsm-output-map)))
  :rule-classes nil))

(defthm fq468-g50-accepted-embedding-response-pops-the-shell-fifo
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-embedding-reader-reply-clock k envs outs)
                  (fq468-q2-live-clock :response k envs outs)
                  (fq468-q2-physical-ring-ok :response k outs))
             (and (equal (fq468-q2-pin :response 'pop-seen k outs) 1)
                  (equal (fq468-embedding-memory-pin 'reader-rsp-valid k outs) 1)
                  (equal (fq468-embedding-memory-pin 'rsp-ready-seen k outs) 1)
                  (equal (fq468-q2-outgoing :response k outs)
                         (cons (fq468-embedding-memory-pin 'reader-fault k outs)
                               (fq468-embedding-memory-pin 'reader-data k outs))))))
  :hints (("Goal"
           :use ((:instance fq468-shell-reader-reply-clock-has-an-unforced-low-sample
                   (outs (fq468-outputs envs initst)))
                 fq468-shell-response-origin-low-sample-extends-to-the-clock-indices
                 fq468-shell-response-and-reader-probes-observe-the-same-fifo
                 (:instance fq468-g50-owned-shell-response-is-accepted-by-the-embedding-reader (base-cycle k))
                 (:instance fq468-g50-rsp-queue-control-step (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-embedding-reader-reply-clock fq468-embedding-memory-pin fq468-q2-live-clock
                            fq468-q2-reset-samples fq468-q2-constraints fq468-q2-physical-ring-ok fq468-q2-ring-ok
                            fq468-q2-pin fq468-q2-map fq468-q2-outgoing fq468-q2-pop fq468-outputs fq468-clock
                            fq468-rsp-queue-edge-fsm-output-map fq468-embedding-memory-edge-fsm-output-map
                            unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            fq468-q2-defined-record fq468-q2-incoming lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
