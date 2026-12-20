(in-package "SV")

(include-book "service-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "step-replay-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Observe both sides of the physical embedding port. The token input
; of u_fixed_embedding is the shell's unreset synchronous RAM latch.
(defund fq684-embed-fire (k outs)
  (and (equal (fq676-pin 'embed-start-valid-seen k outs) 1)
       (equal (fq676-pin 'embed-start-ready-seen k outs) 1)))

(defund fq684-embed-token (k outs)
  (fq468-embedding-pin 'token-seen k outs))

(defthm fq684-embed-token-is-tape-latch
  (equal (fq684-embed-token k outs) (fq468-tape-pin 'read-token k outs))
  :hints (("Goal"
           :in-theory (e/d (fq684-embed-token fq468-embedding-pin fq468-tape-pin
                            (:e fq468-embedding-token-edge-fsm-output-map)
                            (:e fq468-first-tape-edge-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil)

; Derive valid from the shell state, fault contacts and CLEAR. The
; embed-valid override is deliberately absent from this proof.
(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq684-embed-valid-algebra
     :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
     :input-vars () :spec-override-vars () :override-vars (phase clear fail upstream child-fault)
     :unsigned-byte-hyps t :output-vars (embed-offer)
     :concl (equal embed-offer
                   (if (and (equal phase 2) (equal clear 0) (equal fail 0)
                            (equal upstream 0) (equal child-fault 0)) 1 0))
     :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq684-g50-embed-valid
     :svtv-spec-thmname fq684-embed-valid-algebra :eliminate-override-vars :all :rule-classes nil)))

(local
 (defthm fq684-embed-register-widths
   (implies (fq676-reached-p k outs)
            (and (unsigned-byte-p 5 (fq676-pin 'phase-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'fail-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'owner-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'tape-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'committed-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'position-seen k outs))))
   :hints (("Goal" :in-theory (enable fq676-reached-p fq676-shell-invariant)))
   :rule-classes nil))

; The inactive payloads of other board units need no width assumptions.
(defthm fq684-g50-embed-offer-and-latch
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq676-pin 'phase-seen k outs))
         (token (fq468-tape-pin 'read-token k outs)))
    (implies (and (fq676-reached-p k outs) (fq676-clock-p k envs outs))
             (and (implies (equal (fq676-pin 'embed-start-valid-seen k outs) 1)
                           (equal phase 2))
                  (iff (fq684-embed-fire k outs) (equal (fq468-embedding-pin 'accept k outs) 1))
                  (implies (and (equal phase 2) (unsigned-byte-p 12 token))
                           (equal (fq468-tape-pin 'read-token (+ 2 k) outs) token)))))
  :hints (("Goal"
           :use ((:instance fq684-embed-register-widths (outs (fq468-outputs envs initst)))
                 (:instance fq684-g50-embed-valid (base-cycle k))
                 (:instance fq468-g50-embedding-start-is-the-physical-handshake (base-cycle k))
                 (:instance fq468-g50-disabled-tape-read-retains-the-latch
                  (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq676-clock-p fq676-contacts-defined-p fq676-reached-p
                            fq684-embed-fire fq676-pin fq468-embedding-pin fq468-tape-pin
                            fq468-clock fq468-outputs
                            (:e fq676-step-ports-fsm-constraints)
                            (:e fq468-step-replay-edge-fsm-constraints)
                            (:e fq468-embedding-token-edge-fsm-constraints)
                            (:e fq676-step-ports-fsm-output-map)
                            (:e fq468-step-replay-edge-fsm-output-map)
                            (:e fq468-embedding-token-edge-fsm-output-map)
                            (:e fq468-first-tape-edge-fsm-output-map)
                            (:e fq468-step-replay-spec) (:e fq468-embedding-token-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

; Qualify the successor only when still active. CLEAR, reset and faults
; may interrupt the job even on a clock with a handshake.
(defund fq684-embed-flow (phase valid ready next-phase)
  (implies (fq684-live next-phase)
           (iff (equal next-phase 2)
                (or (equal phase 1)
                    (and (equal phase 2)
                         (not (and (equal valid 1) (equal ready 1))))))))

(defund fq684-embed-flow-at (k outs)
  (fq684-embed-flow (fq676-pin 'phase-seen k outs)
                    (fq676-pin 'embed-start-valid-seen k outs)
                    (fq676-pin 'embed-start-ready-seen k outs)
                    (fq676-pin 'phase-seen (+ 2 k) outs)))

(defun fq684-embed-flow-name (case)
  (fq676-phase-event 'fq684-embed-g50-flow- case))

(defun fq684-embed-flow-events (cases)
  (if (endp cases)
      nil
    (let* ((case (car cases))
           (name (fq676-phase-event 'fq684-embed-flow-algebra- case)))
      (list*
       `(def-svtv-generalized-thm ,name
          :svtv fq676-step-ports :svtv-spec fq676-step-spec
          :input-vars () :spec-override-vars ()
          :override-vars (reset-low reset-rise reset-after clear-low clear-rise
                          ,@(fq661-step-case-inputs case *fq676-contacts*))
          :unsigned-byte-hyps t
          :output-vars (next-phase)
          :hyp (and (fq676-shell-invariant phase fail owner tape committed position)
                    ,(fq676-case-hyp case))
          :concl (fq684-embed-flow phase embed-start-valid embed-start-ready next-phase)
          :lemma-args (:rule-classes nil) :rule-classes nil)
       `(def-svtv-to-fsm-thm ,(fq684-embed-flow-name case)
          :svtv-spec-thmname ,name :eliminate-override-vars :all :rule-classes nil)
       (fq684-embed-flow-events (cdr cases))))))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrites fq676-shell-invariant fq684-live fq684-embed-flow))
 (make-event (cons 'progn (fq684-embed-flow-events (fq676-cases)))))

(defun fq684-embed-sample-name (case)
  (fq676-phase-event 'fq684-embed-sampled- case))

(defun fq684-embed-sampled-case-events (cases)
  (if (endp cases)
      nil
    (let ((case (car cases)))
      (cons
       `(local
         (defthm ,(fq684-embed-sample-name case)
           (let ((outs (fq468-outputs envs initst)))
             (implies (and (fq676-reached-p k outs)
                           (fq676-clock-p k envs outs)
                           (fq676-case-p ',case k outs))
                      (fq684-embed-flow-at k outs)))
           :hints (("Goal"
                    :use ((:instance fq684-embed-register-widths (outs (fq468-outputs envs initst)))
                          (:instance ,(fq684-embed-flow-name case)
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                    :in-theory (e/d (fq676-clock-p fq676-contacts-defined-p fq676-case-p
                                     fq676-reached-p fq684-embed-flow-at fq676-pin
                                     fq468-clock fq468-outputs
                                     (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                                    ((tau-system) fsm-eval g50-candidate-board-fsm
                                     lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                                     lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                     (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
                    :do-not-induct t))
           :rule-classes nil))
       (fq684-embed-sampled-case-events (cdr cases))))))

(defun fq684-embed-sampled-names (cases)
  (if (endp cases)
      nil
    (cons (fq684-embed-sample-name (car cases)) (fq684-embed-sampled-names (cdr cases)))))

(encapsulate nil
 (make-event (cons 'progn (fq684-embed-sampled-case-events (fq676-cases))))
 (make-event
  `(defthm fq684-embed-g50-clock-low
     (let ((outs (fq468-outputs envs initst)))
       (implies (and (fq676-reached-p k outs)
                     (fq676-clock-p k envs outs))
                (fq684-embed-flow-at k outs)))
     :hints (("Goal"
              :use ,(fq684-embed-sampled-names (fq676-cases))
              :in-theory (union-theories (theory 'minimal-theory) '(fq676-case-p))
              :do-not-induct t))
     :rule-classes nil)))

(defthm fq684-g50-embed-edge
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq676-pin 'phase-seen k outs))
         (token (fq468-tape-pin 'read-token k outs))
         (next (+ 2 k)))
    (implies (and (fq676-reached-p k outs) (fq676-clock-p k envs outs))
             (and (implies (equal (fq676-pin 'embed-start-valid-seen k outs) 1)
                           (equal phase 2))
                  (implies (fq684-embed-fire k outs) (equal phase 2))
                  (iff (fq684-embed-fire k outs) (equal (fq468-embedding-pin 'accept k outs) 1))
                  (equal (fq684-embed-token k outs) token)
                  (implies (fq684-active next outs)
                           (iff (equal (fq676-pin 'phase-seen next outs) 2)
                                (or (equal phase 1)
                                    (and (equal phase 2) (not (fq684-embed-fire k outs))))))
                  (implies (and (equal phase 2) (unsigned-byte-p 12 token))
                           (equal (fq468-tape-pin 'read-token next outs) token)))))
  :hints (("Goal"
           :use (fq684-g50-embed-offer-and-latch fq684-embed-g50-clock-low
                 (:instance fq684-embed-token-is-tape-latch (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq684-embed-flow-at fq684-embed-flow fq684-active fq684-embed-fire))
           :do-not-induct t))
  :rule-classes nil)
