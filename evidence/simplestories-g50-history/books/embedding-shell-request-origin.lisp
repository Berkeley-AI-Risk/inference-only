(in-package "SV")

(include-book "embedding-shell-service-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-shell-request-clear-sample :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.clear_i" clear :cond clear-test :output clear-seen)
    ("u_machine.u_machine.u_shell_model_request_queue.out_valid_o" fifo-valid :cond fv-test :output fifo-valid-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_req_ready_o" arbiter-ready :cond ar-test :output arbiter-ready-seen))
   :outputs
   (("u_machine.u_machine.u_private_ddr_arbiter.shell_req_valid_i" arbiter-valid)
    ("u_machine.u_machine.u_shell_model_request_queue.out_ready_i" fifo-ready)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-shell-request-clear-data)
 (make-event
  '(def-svtv-refinement fq468-shell-request-clear-sample fq468-shell-request-clear-data
    :svtv-spec fq468-shell-request-clear-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-request-clear-gate-algebra
    :svtv fq468-shell-request-clear-sample :svtv-spec fq468-shell-request-clear-spec
    :input-vars () :spec-override-vars () :override-vars (clear fifo-valid arbiter-ready)
    :unsigned-byte-hyps t :output-vars (arbiter-valid fifo-ready)
    :concl (and (equal arbiter-valid (if (equal clear 0) fifo-valid 0))
                (equal fifo-ready (if (equal clear 0) arbiter-ready 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-clear-gates-shell-request-valid-and-queue-ready
    :svtv-spec-thmname fq468-shell-request-clear-gate-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-shell-admission-origin-algebra
    :svtv fq468-model-arbiter-edge :svtv-spec fq468-model-arbiter-spec
    :input-vars () :spec-override-vars ()
    :override-vars (terminal lock count shell-request shell-address)
    :override-var-bindings ((layer-request 0) (private-ready 1))
    :unsigned-byte-hyps t
    :lemma-args (:rule-classes nil) :rule-classes nil
    :output-vars (private-request private-address shell-request-ready)
    :concl (implies (equal private-request 1)
                    (and (equal terminal 0) (equal lock 1) (< count 16)
                         (equal shell-request 1) (< shell-address *fq468-g50-model-service-aperture*)
                         (equal private-address shell-address) (equal shell-request-ready 1)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-admitted-shell-owner-requires-the-actual-shell-handshake
    :svtv-spec-thmname fq468-arbiter-shell-admission-origin-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-shell-request-clear-pin (key k outs)
  (lhs-eval-zx (cadr (hons-get key (fq468-shell-request-clear-sample-fsm-output-map))) (nth k outs)))

(defund fq468-shell-request-origin-clock (k envs outs)
  (and (fq468-clock (fq468-model-arbiter-edge-fsm-constraints) k envs outs)
       (fq468-clock (fq468-model-owner-edge-fsm-constraints) k envs outs)
       (fq468-clock (fq468-auth-service-edge-fsm-constraints) k envs outs)
       (fq468-clock (fq468-shell-request-clear-sample-fsm-constraints) k envs outs)
       (fq468-q2-live-clock :request k envs outs)
       (fq468-q2-physical-ring-ok :request k outs)
       (unsigned-byte-p 1 (fq468-shell-request-clear-pin 'clear-seen k outs))
       (unsigned-byte-p 1 (fq468-q2-pin :request 'out-valid k outs))
       (unsigned-byte-p 1 (fq468-model-arbiter-pin 'shell-request-ready k outs))
       (unsigned-byte-p 1 (fq468-model-arbiter-pin 'terminal-seen k outs))
       (unsigned-byte-p 1 (fq468-model-arbiter-pin 'lock-seen k outs))
       (unsigned-byte-p 5 (fq468-model-arbiter-pin 'count-seen k outs))
       (unsigned-byte-p 1 (fq468-model-arbiter-pin 'shell-request-seen k outs))
       (unsigned-byte-p 19 (fq468-model-arbiter-pin 'shell-address-seen k outs))
       (unsigned-byte-p 1 (fq468-model-arbiter-pin 'response-seen k outs))
       (unsigned-byte-p 1 (fq468-model-arbiter-pin 'response-ready k outs))
       (unsigned-byte-p 1 (fq468-model-service-pin 'valid-seen k outs))
       (unsigned-byte-p 1 (fq468-model-service-pin 'lock-seen k outs))
       (unsigned-byte-p 1 (fq468-model-service-pin 'fault-seen k outs))
       (unsigned-byte-p 7 (fq468-model-service-pin 'count-seen k outs))))

(local (defthm fq468-shell-request-origin-first-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-shell-request-origin-clock-has-an-unforced-low-sample
  (implies (fq468-shell-request-origin-clock k envs outs)
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal"
           :use fq468-shell-request-origin-first-sample-has-no-overrides
           :in-theory (e/d (fq468-shell-request-origin-clock fq468-clock)
                           ((:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-model-arbiter-pin
                            fq468-model-service-pin nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-shell-request-origin-clock-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-shell-request-origin-looks-at-the-same-handshake
  (let ((fifo (fq468-req-queue-edge-fsm-output-map))
        (arbiter (fq468-model-arbiter-edge-fsm-output-map))
        (auth (fq468-auth-service-edge-fsm-output-map))
        (control (fq468-auth-queue-control-fsm-output-map))
        (write (fq468-auth-request-write-fsm-output-map))
        (owner (fq468-model-owner-edge-fsm-output-map))
        (gate (fq468-shell-request-clear-sample-fsm-output-map)))
    (and (equal (cadr (hons-get 'out-valid fifo)) (cadr (hons-get 'fifo-valid-seen gate)))
         (equal (cadr (hons-get 'ready-seen fifo)) (cadr (hons-get 'fifo-ready gate)))
         (equal (cadr (hons-get 'shell-request-seen arbiter)) (cadr (hons-get 'arbiter-valid gate)))
         (equal (cadr (hons-get 'shell-request-ready arbiter)) (cadr (hons-get 'arbiter-ready-seen gate)))
         (equal (cadr (hons-get 'accepted auth)) (cadr (hons-get 'admit-seen control)))
         (equal (cadr (hons-get 'address-seen auth)) (cadr (hons-get 'address-seen write)))
         (equal (cadr (hons-get 'layer-request-seen arbiter)) (cadr (hons-get 'layer-seen owner)))))
  :hints (("Goal" :in-theory (enable fq468-req-queue-edge-fsm-output-map fq468-model-arbiter-edge-fsm-output-map
                                    fq468-auth-service-edge-fsm-output-map fq468-auth-queue-control-fsm-output-map
                                    fq468-auth-request-write-fsm-output-map fq468-model-owner-edge-fsm-output-map
                                    fq468-shell-request-clear-sample-fsm-output-map)))
  :rule-classes nil))

(local (defthm fq468-auth-shell-admission-exposes-the-request-ready-valid-and-address
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-shell-request-origin-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
                  (equal (fq468-owner-pin 'layer-seen k outs) 0))
             (and (equal (fq468-model-arbiter-pin 'terminal-seen k outs) 0)
                  (equal (fq468-model-arbiter-pin 'lock-seen k outs) 1)
                  (equal (fq468-model-arbiter-pin 'shell-request-seen k outs) 1)
                  (equal (fq468-model-arbiter-pin 'layer-request-seen k outs) 0)
                  (equal (fq468-model-arbiter-pin 'private-ready-seen k outs) 1)
                  (equal (fq468-model-service-pin 'lock-seen k outs) 1)
                  (equal (fq468-model-service-pin 'fault-seen k outs) 0)
                  (< (fq468-model-arbiter-pin 'count-seen k outs) 16)
                  (< (fq468-model-service-pin 'count-seen k outs) 64)
                  (< (fq468-q2-outgoing :request k outs) *fq468-g50-model-service-aperture*)
                  (unsigned-byte-p 19 (fq468-q2-outgoing :request k outs))
                  (equal (fq468-auth-request-write-pin 'address-seen k outs) (fq468-q2-outgoing :request k outs))
                  (equal (fq468-q2-pin :request 'out-valid k outs) 1)
                  (equal (fq468-q2-pin :request 'ready-seen k outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-shell-request-origin-clock-has-an-unforced-low-sample
                   (outs (fq468-outputs envs initst)))
                 fq468-shell-request-origin-looks-at-the-same-handshake
                 fq468-g50-arbiter-and-shell-queue-pin-aliases
                 fq468-g50-auth-service-and-model-arbiter-pin-aliases
                 (:instance fq468-g50-clear-gates-shell-request-valid-and-queue-ready (base-cycle k))
                 (:instance fq468-g50-auth-service-accepts-a-model-request-when-locked-and-ready (base-cycle k))
                 (:instance fq468-g50-admitted-shell-owner-requires-the-actual-shell-handshake (base-cycle k)))
           :in-theory (e/d (fq468-shell-request-origin-clock fq468-outputs fq468-clock fq468-q2-outgoing fq468-q2-pin fq468-q2-map
                            fq468-model-arbiter-pin fq468-model-service-pin fq468-owner-pin fq468-auth-queue-control-pin
                            fq468-auth-request-write-pin fq468-req-queue-edge-fsm-output-map fq468-model-arbiter-edge-fsm-output-map
                            fq468-auth-service-edge-fsm-output-map fq468-auth-queue-control-fsm-output-map
                            fq468-auth-request-write-fsm-output-map fq468-model-owner-edge-fsm-output-map
                            fq468-shell-request-clear-pin fq468-shell-request-clear-sample-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fq468-q2-live-clock
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            fq468-q2-physical-ring-ok lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-shell-request-ready-valid-is-a-fifo-pop
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-q2-live-clock :request k envs outs)
                  (fq468-q2-physical-ring-ok :request k outs)
                  (equal (fq468-q2-pin :request 'out-valid k outs) 1)
                  (equal (fq468-q2-pin :request 'ready-seen k outs) 1))
             (equal (fq468-q2-pin :request 'pop-seen k outs) 1)))
  :hints (("Goal"
           :use (fq468-shell-request-origin-clock-indices
                 (:instance fq468-g50-req-queue-control-step (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-q2-ring-ok fq468-q2-reset-samples fq468-q2-constraints
                            fq468-q2-pin fq468-q2-map fq468-q2-pop fq468-req-queue-edge-fsm-output-map fq468-clock fq468-outputs
                            unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fq468-q2-defined-record
                            fq468-q2-incoming lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-an-authenticated-shell-admission-is-a-shell-request-pop
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-shell-request-origin-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
                  (equal (fq468-owner-pin 'layer-seen k outs) 0))
             (and (fq468-q2-live-clock :request k envs outs)
                  (equal (fq468-q2-pin :request 'pop-seen k outs) 1)
                  (fq468-shell-service-request-clock k envs outs)
                  (equal (fq468-auth-request-write-pin 'address-seen k outs) (fq468-q2-outgoing :request k outs)))))
  :hints (("Goal"
           :use (fq468-auth-shell-admission-exposes-the-request-ready-valid-and-address
                 fq468-shell-request-ready-valid-is-a-fifo-pop)
           :in-theory (e/d (fq468-shell-request-origin-clock fq468-shell-service-request-clock)
                           (fq468-clock fq468-outputs fq468-auth-queue-control-pin fq468-owner-pin fq468-q2-live-clock
                            fq468-q2-physical-ring-ok fq468-q2-pin fq468-q2-outgoing fq468-model-arbiter-pin
                            fq468-model-service-pin fq468-auth-request-write-pin unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
