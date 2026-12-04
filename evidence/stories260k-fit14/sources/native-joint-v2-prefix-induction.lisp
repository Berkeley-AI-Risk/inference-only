; Carry the literal observer and the reference induction along the same clocks.
(in-package "SV")

(include-book "native-joint-v2-prefix-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-arithmetic-effect-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-joined-prefix-supplies-the-original-service-and-exclusive-owner
   (implies (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
     (and (acl2::m5ds-exclusive-reference-owner-p ref)
          (s14-joint-service-agrees rom prior phase ref)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
           s14-joint-public-and-storage-alignment)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-live-plan-has-the-recorded-owner
   (implies (and (s14-observer-live-owner-agrees ghost ref) (acl2::tp-get :plan ref))
     (equal (car ghost) (acl2::tp-get :owner ref)))
   :hints (("Goal" :in-theory (enable s14-observer-live-owner-agrees)))))

(local
 (defthmd s14-v2-recorded-edge-advances-by-one
   (equal (+ 1 (len (append past (list pins)))) (1+ (+ 1 (len past))))))

(local
 (defthmd s14-v2-next-numbered-clock-is-natural
   (implies (natp edge) (natp (1+ edge)))))

(defthmd s14-v2-prefix-clock-qualifies-the-record-and-preserves-the-state
  (b* (((list prior ghost & & ref & & & & & &) prefix))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (s14-v2-prefix-selected-clock-data-p pins rom prefix))
      (and (s14-effect-history-sample-ready pins prior ghost rom ref)
           (s14-service-numerical-clock-inputs pins rom prior ref)
           (s14-scratch-service-data-p pins rom prior ref)
           (s14-v2-prefix-state-p bank probe rom tape (s14-v2-prefix-clock bank pins rom prefix)))))
  :hints (("Goal"
    :use ((:instance s14-arithmetic-and-effect-providers-advance-one-literal-observer-clock
             (prior (car prefix)) (ghost (cadr prefix)) (edge (caddr prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (marks (cadr (cddddr prefix)))
             (defined (caddr (cddddr prefix))) (slot (cadddr (cddddr prefix)))
             (fetch (car (cddddr (cddddr prefix)))) (winner (cadr (cddddr (cddddr prefix))))
             (past (caddr (cddddr (cddddr prefix))))
             (intake (let ((fetch (car (cddddr (cddddr prefix)))))
                       (list (car fetch) (car (cddddr fetch)) (cadr (cddddr fetch))))))
          (:instance s14-every-actual-service-clock-keeps-the-qualified-slot-entry
             (prior (car prefix)) (phase (cadddr prefix)) (edge (caddr prefix))
             (ref (car (cddddr prefix))) (slot (cadddr (cddddr prefix))))
          (:instance s14-literal-service-keeps-the-original-transaction-of-the-recorded-fitted-slot
             (prior (car prefix)) (edge (caddr prefix))
             (ref (car (cddddr prefix))) (witness (cadddr (cddddr prefix))))
          (:instance s14-one-service-clock-keeps-the-two-slot-and-observer-samples-identical
             (prior (car prefix)) (ghost (cadr prefix)) (edge (caddr prefix))
             (ref (car (cddddr prefix))) (slot (cadddr (cddddr prefix)))
             (fetch (car (cddddr (cddddr prefix)))))
          (:instance s14-the-actual-fetch-path-retains-both-checked-fetch-samples-through-issue
             (prior (car prefix)) (ghost (cadr prefix)) (edge (caddr prefix))
             (ref (car (cddddr prefix))) (witness (car (cddddr (cddddr prefix)))))
          (:instance s14-reached-live-plan-has-the-recorded-owner
             (ghost (cadr prefix)) (ref (car (cddddr prefix))))
          (:instance acl2::m5d-reference-shadow-prefix-records-the-original-successor-on-the-next-pin
             (acl2::past (caddr (cddddr (cddddr prefix)))) (acl2::pins pins) (acl2::rom rom))
          (:instance s14-joined-prefix-supplies-the-original-service-and-exclusive-owner
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
             (marks (cadr (cddddr prefix))) (defined (caddr (cddddr prefix)))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-v2-prefix-clock
          s14-v2-prefix-selected-clock-data-p member-equal (:e natp) (:e equal)
          s14-v2-next-numbered-clock-is-natural
          s14-v2-recorded-edge-advances-by-one (:type-prescription len)
          (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-v2-prefix-selected-history-p (bank history rom prefix)
  (if (endp history)
      t
    (and (s14-v2-prefix-selected-clock-data-p (car history) rom prefix)
         (s14-v2-prefix-selected-history-p bank (cdr history) rom
           (s14-v2-prefix-clock bank (car history) rom prefix)))))

(defthmd s14-v2-joined-prefix-state-and-clock-data-establish-the-exact-effect-history
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                (s14-v2-prefix-state-p bank probe rom tape prefix)
                (s14-v2-prefix-selected-history-p bank history rom prefix))
    (s14-effect-history-ready history (car prefix) (cadr prefix) (caddr prefix) rom (car (cddddr prefix))))
  :hints (("Goal"
    :induct (s14-v2-prefix-selected-history-p bank history rom prefix)
    :in-theory (union-theories '(s14-v2-prefix-selected-history-p
          s14-effect-history-ready endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-v2-prefix-clock-qualifies-the-record-and-preserves-the-state
             (pins (car history))))
    :in-theory (union-theories '(s14-v2-prefix-selected-history-p s14-v2-prefix-clock
          s14-effect-history-ready endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

