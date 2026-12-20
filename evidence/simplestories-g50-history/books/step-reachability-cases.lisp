(in-package "SV")

(include-book "step-reachability-ports" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; A wire handshake identifies a pending replay even when a fault
; overrides the next phase. Reset may also interrupt a sampled edge.
(defund fq676-step-effect (step-take need-replay phase committed tape
                          reset-low reset-rise reset-after clear-rise
                          next-phase next-fail next-position next-tape)
  (implies (equal step-take 1)
           (and (equal phase 0) (< committed tape) (equal need-replay 1)
                (not (equal next-phase 11))
                (implies (and (equal reset-low 1) (equal reset-rise 1) (equal reset-after 1)
                              (equal clear-rise 0))
                         (and (equal next-position committed)
                              (equal next-tape tape)
                              (or (and (equal next-fail 0) (equal next-phase 1))
                                  (and (equal next-fail 1) (equal next-phase 31))))))))

; Do not demand known values from inactive payload buses. The seven
; enables are disjoint, and OTHERWISE covers every other clock.
(defconst *fq676-data-conditions*
  (cons '(publish (and (equal phase 21) (equal extra-row 0) (equal complete 1)))
        *fq661-step-data-conditions*))

(defun fq676-cases ()
  (cons 'otherwise (strip-cars *fq676-data-conditions*)))

(defun fq676-case-hyp (case)
  (if (eq case 'otherwise)
      (list 'not (cons 'or (strip-cadrs *fq676-data-conditions*)))
    (cadr (assoc-eq case *fq676-data-conditions*))))

(defun fq676-phase-event (prefix case)
  (acl2::packn-pos (list prefix case) 'fq676-shell-invariant))

(defun fq676-lift-name (case)
  (fq676-phase-event 'fq676-g50-shell-invariant- case))

(defun fq676-case-events (cases)
  (if (endp cases)
      nil
    (let* ((case (car cases))
           (name (fq676-phase-event 'fq676-invariant-algebra- case)))
      (list*
       `(def-svtv-generalized-thm ,name
          :svtv fq676-step-ports :svtv-spec fq676-step-spec
          :input-vars () :spec-override-vars ()
          :override-vars (reset-low reset-rise reset-after clear-low clear-rise
                          ,@(fq661-step-case-inputs case *fq676-contacts*))
          :unsigned-byte-hyps t
          :output-vars (next-phase next-fail next-owner next-tape next-committed next-position
                        step-take need-replay)
          :hyp (and (fq676-shell-invariant phase fail owner tape committed position)
                    ,(fq676-case-hyp case))
          :concl (and (fq676-shell-invariant next-phase next-fail next-owner next-tape
                                             next-committed next-position)
                      (fq676-step-effect step-take need-replay phase committed tape
                                         reset-low reset-rise reset-after clear-rise
                                         next-phase next-fail next-position next-tape))
          :lemma-args (:rule-classes nil) :rule-classes nil)
       `(def-svtv-to-fsm-thm ,(fq676-lift-name case)
          :svtv-spec-thmname ,name :eliminate-override-vars :all :rule-classes nil)
       (fq676-case-events (cdr cases))))))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrites fq676-shell-invariant fq676-step-effect))
 (make-event (cons 'progn (fq676-case-events (fq676-cases)))))
