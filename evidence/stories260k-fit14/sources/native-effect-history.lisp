(in-package "SV")
(include-book "native-effect-history-reset" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-history-phases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-m1-greedy" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; Follow the physical runner, including the observer's complete return value.
; In particular ISSUE uses the address history left by both FETCH clocks.
(defun s14-effect-history-ready (history prior ghost edge rom ref)
  (if (endp history)
      t
    (b* ((pins (car history))
         ((mv next pre post) (s14-native-observed-rise prior pins))
         ((mv & next-ghost) (s14-physical-record pre post edge ghost)))
      (and (s14-effect-history-sample-ready pins prior ghost rom ref)
           (s14-effect-history-ready (cdr history) next next-ghost (1+ edge)
                                     rom (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-effect-ready-history-supplies-joint-service-readiness
  (implies (s14-effect-history-ready history prior ghost edge rom ref)
    (s14-joint-service-history-ready history edge rom prior ref))
  :hints (("Goal"
    :induct (s14-effect-history-ready history prior ghost edge rom ref)
    :in-theory (union-theories
       '(s14-effect-history-ready (:induction s14-effect-history-ready)
         s14-joint-service-history-ready endp)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
                     (sample (car history))))
    :in-theory (union-theories
       '(s14-effect-history-ready s14-joint-service-history-ready
         s14-effect-history-sample-ready endp)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-effect-ready-clock-preserves-service-and-observer-owner
   (b* (((mv next pre post) (s14-native-observed-rise prior pins))
        ((mv & next-ghost) (s14-physical-record pre post edge ghost))
        (next-phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
        (next-ref (acl2::m5ds-next pins edge rom ref)))
     (implies (and (s14-joint-service-agrees rom prior phase ref)
                   (s14-observer-live-owner-agrees ghost ref)
                   (s14-effect-history-sample-ready pins prior ghost rom ref))
       (and (s14-joint-service-agrees rom next next-phase next-ref)
            (s14-observer-live-owner-agrees next-ghost next-ref))))
   :hints (("Goal"
     :use ((:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
                      (sample pins))
           s14-the-actual-clock-preserves-uart-cursor-cache-and-tape-together
           s14-joint-ready-clock-provides-the-actual-observer-owner-contacts
           (:instance s14-observer-owner-agreement-is-preserved-by-live-and-new-physical-plan-clocks
                      (pre (mv-nth 1 (s14-native-observed-rise prior pins)))
                      (post (mv-nth 2 (s14-native-observed-rise prior pins)))))
     :in-theory (union-theories
        '(s14-effect-history-sample-ready s14-joint-service-agrees
          s14-routed-uart-agrees s14-observer-live-next-plan-contacts-match)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-effect-history-induct (history prior ghost edge rom phase ref)
   (if (endp history)
       (list prior ghost phase ref)
     (b* ((pins (car history))
          ((mv next pre post) (s14-native-observed-rise prior pins))
          ((mv & next-ghost) (s14-physical-record pre post edge ghost)))
       (s14-effect-history-induct
          (cdr history) next next-ghost (1+ edge) rom
          (s14-routed-uart-phase-next prior phase (car pins) (cadr pins))
          (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-phase-ready-finite-physical-histories-match-literal-v2-effects
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (s14-observer-live-owner-agrees ghost ref)
                (s14-effect-history-ready history prior ghost edge rom ref))
    (s14-m1-v2-literal-effect-history
      history (s14-physical-history history prior ghost edge) edge rom ref))
  :hints (("Goal"
    :induct (s14-effect-history-induct history prior ghost edge rom phase ref)
    :in-theory (union-theories
       '(s14-effect-history-induct (:induction s14-effect-history-induct)
         s14-effect-history-ready s14-physical-history s14-m1-v2-literal-effect-history
         acl2::m5ds-next mv-nth (:e mv-nth) (:e zp) (:e binary-+)
         endp car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-effect-phase-ready-clock-matches-the-literal-v2-record
                     (pins (car history)))
          (:instance s14-effect-ready-clock-preserves-service-and-observer-owner
                     (pins (car history))))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-phase-ready-literal-board-run-from-reset-matches-v2-effects
  (let* ((cold (s14-native-cold powerup))
         (after (s14-public-native-high cold 0 1))
         (initial (acl2::tp-reset))
         (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (s14-effect-history-ready history after nil 1 rom initial)
      (and (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (s14-m1-v2-literal-effect-history history (cdr records) 1 rom initial))))
  :hints (("Goal"
    :use (s14-literal-board-reset-tail-is-the-post-reset-physical-history
          (:instance s14-routed-uart-agreement-is-established-on-every-physical-reset
                     (prior (s14-native-cold powerup)) (rx 1))
          (:instance m5ds-reset-defines-the-empty-cache-and-tape-for-any-cold-physical-state
                     (physical (s14-public-native-high (s14-native-cold powerup) 0 1)))
          (:instance s14-phase-ready-finite-physical-histories-match-literal-v2-effects
                     (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
                     (ghost nil) (edge 1) (phase nil) (ref (acl2::tp-reset))))
    :in-theory (union-theories
       '(s14-public-native-high s14-joint-service-agrees
         s14-observer-live-owner-agrees (:e acl2::tp-reset) (:e acl2::tp-get)
         (:e bitp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
