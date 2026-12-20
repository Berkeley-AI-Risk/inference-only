(in-package "SV")

(include-book "step-reachability-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Count the positions read in the epoch, including one read in flight
; before layer retirement. Phase 1 reads RAM on its outgoing edge.
(defund fq684-live (phase)
  (and (<= 1 phase) (<= phase 22)))

(defund fq684-frontier (phase committed)
  (+ (if (and (<= 2 phase) (<= phase 10)) 1 0) committed))

(defund fq684-original-length (phase tape)
  (+ (if (equal phase 22) -1 0) tape))

(defund fq684-cursor (phase fail tape committed position)
  (and (or (<= phase 23) (equal phase 31))
       (implies (fq684-live phase) (equal fail 0))
       (implies (and (<= 1 phase) (<= phase 10)) (equal position committed))
       (implies (and (<= 11 phase) (<= phase 21)) (equal committed tape))
       (implies (equal phase 22) (equal (+ 1 committed) tape))
       (implies (equal phase 23) (equal tape 0))))

; Token hold has one more word than the STEP started with, irrespective
; of the duration of the hold. The count can change on a faulting edge.
(defund fq684-flow (phase tape committed position step-take token-take
                     reset-low reset-rise reset-after clear-low complete extra-row
                     next-phase next-fail next-tape next-committed next-position)
  (let ((keep (and (equal reset-low 1) (equal reset-rise 1)
                   (equal reset-after 1) (equal clear-low 0))))
    (and
     (fq684-cursor next-phase next-fail next-tape next-committed next-position)
     (implies (fq684-live next-phase)
              (and keep
                   (if (equal step-take 1)
                       (and (equal phase 0) (equal next-phase 1)
                            (equal next-tape tape) (equal next-committed committed)
                            (equal next-position committed) (< committed tape))
                     (and (fq684-live phase)
                          (equal (fq684-original-length next-phase next-tape)
                                 (fq684-original-length phase tape))
                          (equal (fq684-frontier next-phase next-committed)
                                 (if (equal phase 1)
                                     (+ 1 (fq684-frontier phase committed))
                                   (fq684-frontier phase committed)))
                          (implies (equal phase 1)
                                   (and (equal position committed) (equal next-phase 2)))
                          (implies (equal phase 22)
                                   (and (equal next-phase 22) (equal token-take 0)))
                          (implies (and (equal next-phase 22) (not (equal phase 22)))
                                   (and (equal phase 21) (equal complete 1)
                                        (equal extra-row 0) (equal next-tape (+ 1 tape))))
                          (implies (and (equal phase 21) (not (equal next-phase 22)))
                                   (and (equal next-phase 21) (equal complete 0)))
                          (implies (and (equal next-phase 21) (not (equal phase 21)))
                                   (equal phase 20))))))
     (implies (and keep (fq684-live phase) (not (fq684-live next-phase)))
              (or (and (equal next-phase 31) (equal next-fail 1))
                  (and (equal phase 22) (equal token-take 1) (equal next-phase 0))))
     (implies (and (equal phase 22) (equal token-take 1) keep)
              (and (or (equal next-phase 0) (equal next-phase 31))
                   (equal next-committed committed) (equal next-tape tape)))
     (implies (and keep (equal phase 0)) (equal next-committed committed))
     (implies (not keep)
              (and (equal next-tape 0) (equal next-committed 0)
                   (not (fq684-live next-phase)))))))

(defun fq684-flow-name (case)
  (fq676-phase-event 'fq684-g50-flow- case))

(defun fq684-flow-events (cases)
  (if (endp cases)
      nil
    (let* ((case (car cases))
           (name (fq676-phase-event 'fq684-flow-algebra- case)))
      (list*
       `(def-svtv-generalized-thm ,name
          :svtv fq676-step-ports :svtv-spec fq676-step-spec
          :input-vars () :spec-override-vars ()
          :override-vars (reset-low reset-rise reset-after clear-low clear-rise
                          ,@(fq661-step-case-inputs case *fq676-contacts*))
          :unsigned-byte-hyps t
          :output-vars (next-phase next-fail next-tape next-committed next-position step-take)
          :hyp (and (fq676-shell-invariant phase fail owner tape committed position)
                    (fq684-cursor phase fail tape committed position)
                    ,(fq676-case-hyp case))
          :concl (fq684-flow phase tape committed position step-take token-take
                              reset-low reset-rise reset-after clear-low complete extra-row
                              (4vec->lower next-phase) (4vec->lower next-fail)
                              (4vec->lower next-tape) (4vec->lower next-committed)
                              (4vec->lower next-position))
          :lemma-args (:rule-classes nil) :rule-classes nil)
       `(def-svtv-to-fsm-thm ,(fq684-flow-name case)
          :svtv-spec-thmname ,name :eliminate-override-vars :all :rule-classes nil)
       (fq684-flow-events (cdr cases))))))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrites fq676-shell-invariant fq684-cursor fq684-live
                               fq684-frontier fq684-original-length fq684-flow))
 (make-event (cons 'progn (fq684-flow-events (fq676-cases)))))
