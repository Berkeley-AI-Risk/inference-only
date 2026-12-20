(in-package "SV")

(include-book "embedding-arbiter-owner-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-response-order" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-model-rank" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-model-transfer-join :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_auth.request_valid_i" req-valid :cond req-valid-test :output req-valid-seen)
    ("u_machine.u_auth.request_ready_o" req-ready :cond req-ready-test :output req-ready-seen)
    ("u_machine.u_auth.response_valid_o" rsp-valid :cond rsp-valid-test :output rsp-valid-seen)
    ("u_machine.u_auth.response_ready_i" rsp-ready :cond rsp-ready-test :output rsp-ready-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_count_q" owners :cond owners-test :output owners-seen))
   :outputs
   (("u_machine.u_auth.request_fire" admit)
    ("u_machine.u_auth.response_fire" retire)
    ("u_machine.u_machine.u_private_ddr_arbiter.request_transfer" push-owner)
    ("u_machine.u_machine.u_private_ddr_arbiter.response_has_owner" pop-owner)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-model-transfer-join-data)
 (make-event
  '(def-svtv-refinement fq468-model-transfer-join fq468-model-transfer-join-data
    :svtv-spec fq468-model-transfer-join-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-model-transfer-join-algebra
    :svtv fq468-model-transfer-join :svtv-spec fq468-model-transfer-join-spec
    :input-vars () :spec-override-vars () :override-vars (req-valid req-ready rsp-valid rsp-ready owners)
    :unsigned-byte-hyps t :output-vars (admit retire push-owner pop-owner)
    :concl (and (equal push-owner admit)
                (equal pop-owner (if (equal owners 0) 0 retire)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-service-and-arbiter-share-the-model-transfers
    :svtv-spec-thmname fq468-model-transfer-join-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-model-transfer-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-model-transfer-join-fsm-output-map))) (nth k outs)))

(defund fq468-model-aligned-occupancy (k outs)
  (equal (fq468-owner-pin 'count-seen k outs)
         (+ (fq468-auth-queue-control-pin 'req-count-seen k outs)
            (fq468-auth-queue-control-pin 'rsp-count-seen k outs))))

(defund fq468-model-alignment-clock (k envs outs)
  (and (fq468-g50-owner-clock k envs outs)
       (fq468-auth-healthy-queue-clock k envs outs)
       (fq468-clock (fq468-model-transfer-join-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq468-model-transfer-pin 'req-valid-seen k outs))
       (unsigned-byte-p 1 (fq468-model-transfer-pin 'req-ready-seen k outs))
       (unsigned-byte-p 1 (fq468-model-transfer-pin 'rsp-valid-seen k outs))
       (unsigned-byte-p 1 (fq468-model-transfer-pin 'rsp-ready-seen k outs))))

(local (defthm fq468-model-alignment-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-model-alignment-first-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-model-alignment-clock-uses-an-unforced-low-sample
  (implies (fq468-model-alignment-clock k envs outs)
           (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil)))
  :hints (("Goal"
           :use ((:instance fq468-model-alignment-first-sample-has-no-overrides (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-model-alignment-clock fq468-clock)
                           ((:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            fq468-g50-owner-clock fq468-auth-healthy-queue-clock nth nthcdr take))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-occupancy-probes-share-their-registers
  (and (equal (fq468-owner-pin 'next-count k outs) (fq468-owner-pin 'count-seen k outs))
       (equal (fq468-auth-queue-control-pin 'next-req-count k outs)
              (fq468-auth-queue-control-pin 'req-count-seen k outs))
       (equal (fq468-auth-queue-control-pin 'next-rsp-count k outs)
              (fq468-auth-queue-control-pin 'rsp-count-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-owner-pin fq468-auth-queue-control-pin
                                    fq468-model-owner-edge-fsm-output-map
                                    fq468-auth-queue-control-fsm-output-map)))
  :rule-classes nil))

(local (defthm fq468-model-owner-count-fits-its-pin
  (implies (fq468-g50-owner-ring-ok k outs)
           (unsigned-byte-p 5 (fq468-owner-pin 'count-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-g50-owner-ring-ok fq468-owner-ring-ok)))
  :rule-classes nil))

(local (defthm fq468-model-service-does-not-retire-from-empty-aligned-queues
  (implies (and (fq468-auth-healthy-queue-clock k envs outs)
                (fq468-model-aligned-occupancy k outs)
                (equal (fq468-owner-pin 'count-seen k outs) 0))
           (equal (fq468-auth-queue-control-pin 'retire-seen k outs) 0))
  :hints (("Goal"
           :in-theory (e/d (fq468-auth-healthy-queue-clock fq468-model-aligned-occupancy
                            fq468-service-queue-shape fq468-service-queue-legal-transfer
                            unsigned-byte-p integer-range-p)
                           (fq468-clock fq468-owner-pin fq468-auth-queue-control-pin
                            fq468-service-queue-advance lhs-eval-zx))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-transfer-pins-follow-the-shared-handshakes
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-alignment-clock k envs outs))
             (and (equal (fq468-owner-pin 'push-seen k outs)
                         (fq468-auth-queue-control-pin 'admit-seen k outs))
                  (equal (fq468-owner-pin 'pop-seen k outs)
                         (if (equal (fq468-owner-pin 'count-seen k outs) 0)
                             0
                           (fq468-auth-queue-control-pin 'retire-seen k outs))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-auth-service-and-arbiter-share-the-model-transfers (base-cycle k))
                 (:instance fq468-model-owner-count-fits-its-pin (outs (fq468-outputs envs initst)))
                 (:instance fq468-model-alignment-clock-uses-an-unforced-low-sample
                            (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-model-alignment-clock fq468-model-transfer-pin
                            fq468-auth-queue-control-pin fq468-owner-pin
                            fq468-model-transfer-join-fsm-output-map fq468-auth-queue-control-fsm-output-map
                            fq468-model-owner-edge-fsm-output-map fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            fq468-g50-owner-clock fq468-g50-owner-ring-ok fq468-auth-healthy-queue-clock
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-aligned-live-model-transfer-clocks-have-the-same-admission-and-retirement
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-clock k envs outs))
             (and (equal (fq468-owner-pin 'push-seen k outs)
                         (fq468-auth-queue-control-pin 'admit-seen k outs))
                  (equal (fq468-owner-pin 'pop-seen k outs)
                         (fq468-auth-queue-control-pin 'retire-seen k outs)))))
  :hints (("Goal"
           :use (fq468-model-transfer-pins-follow-the-shared-handshakes
                 (:instance fq468-model-service-does-not-retire-from-empty-aligned-queues
                            (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-model-alignment-clock)
                           (fq468-model-aligned-occupancy fq468-g50-owner-ring-ok fq468-g50-owner-clock
                            fq468-auth-healthy-queue-clock fq468-clock fq468-outputs
                            fq468-owner-pin fq468-auth-queue-control-pin))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-owner-clock-updates-the-owner-count
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-g50-owner-ring-ok k outs) (fq468-g50-owner-clock k envs outs))
             (equal (fq468-owner-pin 'count-seen (+ 2 k) outs)
                    (+ (fq468-owner-pin 'count-seen k outs)
                       (fq468-owner-pin 'push-seen k outs)
                       (- (fq468-owner-pin 'pop-seen k outs))))))
  :hints (("Goal"
           :use (fq468-model-alignment-indices
                 (:instance fq468-model-occupancy-probes-share-their-registers
                            (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-model-owner-ring-records-the-accepted-request-owner
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-owner-pin fq468-g50-owner-ring-ok
                            fq468-owner-ring-ok fq468-owner-transfers-ok fq468-g50-owner-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-service-clock-updates-the-two-queue-counts
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-auth-healthy-queue-clock k envs outs)
             (and (equal (fq468-auth-queue-control-pin 'req-count-seen (+ 2 k) outs)
                         (+ (fq468-auth-queue-control-pin 'req-count-seen k outs)
                            (fq468-auth-queue-control-pin 'admit-seen k outs)
                            (- (fq468-auth-queue-control-pin 'dispatch-seen k outs))))
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen (+ 2 k) outs)
                         (+ (fq468-auth-queue-control-pin 'rsp-count-seen k outs)
                            (fq468-auth-queue-control-pin 'dispatch-seen k outs)
                            (- (fq468-auth-queue-control-pin 'retire-seen k outs)))))))
  :hints (("Goal"
           :use (fq468-model-alignment-indices
                 (:instance fq468-model-occupancy-probes-share-their-registers
                            (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-auth-service-transfers-advance-both-physical-queues
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-auth-healthy-queue-clock fq468-auth-queue-control-pin
                            fq468-service-queue-shape fq468-service-queue-legal-transfer
                            fq468-service-queue-advance fq468-outputs fq468-clock fq468-auth-queue-control-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-model-alignment-is-preserved-across-admission-dispatch-and-retirement
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-clock k envs outs))
             (and (fq468-g50-owner-ring-ok (+ 2 k) outs)
                  (fq468-model-aligned-occupancy (+ 2 k) outs)
                  (equal (fq468-owner-pin 'push-seen k outs)
                         (fq468-auth-queue-control-pin 'admit-seen k outs))
                  (equal (fq468-owner-pin 'pop-seen k outs)
                         (fq468-auth-queue-control-pin 'retire-seen k outs)))))
  :hints (("Goal"
           :use (fq468-g50-aligned-live-model-transfer-clocks-have-the-same-admission-and-retirement
                 (:instance fq468-g50-owner-ring-keeps-and-appends-in-request-order (offset 0))
                 fq468-model-owner-clock-updates-the-owner-count
                 fq468-model-service-clock-updates-the-two-queue-counts)
           :in-theory (e/d (fq468-model-alignment-clock fq468-model-aligned-occupancy)
                           (fq468-auth-healthy-queue-clock fq468-g50-owner-clock fq468-g50-owner-ring-ok
                            fq468-auth-queue-control-pin fq468-owner-pin fq468-clock fq468-outputs))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-model-alignment-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-model-alignment-clock k envs outs)
         (fq468-model-alignment-window (1- n) (+ 2 k) envs outs))))

(defun fq468-model-transfers-align (n k outs)
  (if (zp n)
      t
    (and (equal (fq468-owner-pin 'push-seen k outs) (fq468-auth-queue-control-pin 'admit-seen k outs))
         (equal (fq468-owner-pin 'pop-seen k outs) (fq468-auth-queue-control-pin 'retire-seen k outs))
         (fq468-model-transfers-align (1- n) (+ 2 k) outs))))

(defthm fq468-g50-model-owner-and-authenticated-queues-remain-aligned-through-live-prefixes
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k)))
    (implies (and (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-window n k envs outs))
             (and (fq468-g50-owner-ring-ok end outs)
                  (fq468-model-aligned-occupancy end outs)
                  (fq468-model-transfers-align n k outs))))
  :hints (("Goal"
           :induct (fq468-model-alignment-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-model-alignment-window fq468-model-transfers-align fq468-after-clocks)
                           (fq468-outputs fq468-model-alignment-clock fq468-model-aligned-occupancy
                            fq468-g50-owner-ring-ok fq468-owner-pin fq468-auth-queue-control-pin))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-model-alignment-is-preserved-across-admission-dispatch-and-retirement
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-model-dispatch-preserves-the-ticket-owner-at-the-new-response-tail
  (let* ((outs (fq468-outputs envs initst))
         (responses (fq468-auth-queue-control-pin 'rsp-count-seen k outs))
         (retire (fq468-auth-queue-control-pin 'retire-seen k outs))
         (rank (- responses retire)))
    (implies (and (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen k outs) 1))
             (and (unsigned-byte-p 4 rank)
                  (equal (fq468-owner-at-rank rank (+ 2 k) outs)
                         (fq468-owner-at-rank responses k outs)))))
  :hints (("Goal"
           :use (fq468-g50-aligned-live-model-transfer-clocks-have-the-same-admission-and-retirement
                 (:instance fq468-g50-owner-ring-keeps-and-appends-in-request-order
                   (offset (- (fq468-auth-queue-control-pin 'rsp-count-seen k (fq468-outputs envs initst))
                              (fq468-auth-queue-control-pin 'retire-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-model-alignment-clock fq468-model-aligned-occupancy fq468-auth-healthy-queue-clock
                            fq468-service-queue-shape fq468-service-queue-legal-transfer
                            fq468-g50-owner-ring-ok fq468-owner-ring-ok fq468-owner-at-rank
                            unsigned-byte-p integer-range-p)
                           (fq468-g50-owner-clock fq468-owner-slot fq468-owner-pin fq468-auth-queue-control-pin
                            fq468-outputs fq468-clock logbitp))
           :do-not-induct t))
  :rule-classes nil)

; The first live low sample can release reset after the preceding rising edge.
(defsvtv$ fq468-model-accounting-release :design *g50-board-design*
 :define-macros nil
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" 0)))
  (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" 0)))
  (:label after :inputs (("core_clk_i" 0) ("reset_n_i" 1))
   :outputs (("u_machine.u_machine.u_private_ddr_arbiter.owner_count_q" owner-count)
             ("u_machine.u_machine.u_private_ddr_arbiter.owner_write_pointer_q" owner-write)
             ("u_machine.u_machine.u_private_ddr_arbiter.owner_read_pointer_q" owner-read)
             ("u_machine.u_machine.u_private_ddr_arbiter.owner_fifo_q" owner-bits)
             ("u_machine.u_auth.request_count_q" req-count)
             ("u_machine.u_auth.response_count_q" rsp-count)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-model-accounting-release-data)
 (make-event
  '(def-svtv-refinement fq468-model-accounting-release fq468-model-accounting-release-data
    :svtv-spec fq468-model-accounting-release-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-model-accounting-release-algebra
    :svtv fq468-model-accounting-release :svtv-spec fq468-model-accounting-release-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :output-vars (owner-count owner-write owner-read owner-bits req-count rsp-count)
    :concl (and (equal owner-count 0) (equal owner-write 0) (equal owner-read 0)
                (equal owner-bits 0) (equal req-count 0) (equal rsp-count 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-model-accounting-starts-aligned-at-reset-release
    :svtv-spec-thmname fq468-model-accounting-release-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-owner-and-auth-service-start-empty-together
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k)))
    (implies (fq468-clock (fq468-model-accounting-release-fsm-constraints) k envs outs)
             (and (natp start)
                  (fq468-g50-owner-ring-ok start outs)
                  (fq468-model-aligned-occupancy start outs)
                  (equal (fq468-auth-queue-control-pin 'req-count-seen start outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen start outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-model-accounting-starts-aligned-at-reset-release
                   (base-cycle k) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-model-alignment-indices))
           :in-theory (e/d (fq468-clock fq468-model-aligned-occupancy fq468-g50-owner-ring-ok fq468-owner-ring-ok
                            fq468-owner-slot fq468-owner-pin fq468-auth-queue-control-pin fq468-outputs
                            fq468-model-owner-edge-fsm-output-map fq468-auth-queue-control-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-model-ordinals-stay-aligned-from-a-sampled-reset-release
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (end (fq468-after-clocks n start)))
    (implies (and (fq468-clock (fq468-model-accounting-release-fsm-constraints) k envs outs)
                  (fq468-model-alignment-window n start envs outs))
             (and (fq468-g50-owner-ring-ok end outs)
                  (fq468-model-aligned-occupancy end outs)
                  (fq468-model-transfers-align n start outs))))
  :hints (("Goal"
           :use (fq468-g50-owner-and-auth-service-start-empty-together
                 (:instance fq468-g50-model-owner-and-authenticated-queues-remain-aligned-through-live-prefixes
                   (k (+ 2 k))))
           :in-theory (disable fq468-clock fq468-model-accounting-release-fsm-constraints fq468-model-aligned-occupancy
                               fq468-g50-owner-ring-ok fq468-model-alignment-window fq468-model-transfers-align
                               fq468-after-clocks fq468-outputs)
           :do-not-induct t))
  :rule-classes nil)
