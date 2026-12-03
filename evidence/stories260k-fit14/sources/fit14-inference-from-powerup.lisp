(in-package "ACL2")
(include-book "fit14-inference-only" :dir :fit14-accepted :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "powerup-boundary" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "powerup-rx" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Use the first real external serial sample, including RX=0.
#!SV
(local (defthmd s14-pu-first-record
 (implies (bitp rx)
   (equal (s14-physical-history (cons (list 0 rx) rest) registers ghost edge)
          (cons '(((:uart-tx . 1)) ((:reset)))
                (s14-physical-history rest
                  (mv-nth 0 (s14-native-observed-rise registers (list 0 rx)))
                  nil (1+ edge)))))
 :hints (("Goal"
   :use ((:instance s14-asserted-reset-emits-the-authenticated-record-at-every-clock
          (physical registers)))
   :expand ((s14-physical-history (cons (list 0 rx) rest) registers ghost edge))
   :in-theory (union-theories '(s14-asserted-reset-snapshots s14-physical-record
                s14-native-phase-has-output-triple mv-nth (:e mv-nth) (:e zp) endp car-cons cdr-cons)
                (theory 'minimal-theory))))))

#!SV
(local (defthmd s14-pu-common-tail
 (implies (and (acl2::tp-pins-p pins)
               (svex-envs-agree-except *s14-pu-rx-delay* a b))
   (equal (s14-physical-history pins a ghost edge) (s14-physical-history pins b ghost edge)))
 :hints (("Goal" :cases ((consp pins)) :do-not-induct t
          :expand ((acl2::tp-pins-p pins)
                   (s14-physical-history pins a ghost edge)
                   (s14-physical-history pins b ghost edge))
          :use ((:instance s14-pu-next-rise-identical (pins (car pins))))
          :in-theory (union-theories '(s14-physical-history endp (:e endp)) (theory 'minimal-theory))))))

#!SV
(defthmd s14-pu-real-first-rx-gives-the-same-records
 (implies (and (bitp rx) (acl2::tp-pins-p tail))
   (equal (s14-physical-history (cons (list 0 rx) tail) (s14-native-cold powerup) nil 0)
          (acl2::stories260k-board-run-from-reset powerup tail)))
 :hints (("Goal" :use ((:instance s14-pu-first-record (registers (s14-native-cold powerup))
                                                (ghost nil) (edge 0) (rest tail))
                       (:instance s14-pu-first-record (rx 1) (registers (s14-native-cold powerup))
                                                (ghost nil) (edge 0) (rest tail))
                       (:instance s14-pu-reset-rx-only-changes-the-delay (prior (s14-native-cold powerup)))
                       (:instance s14-pu-common-tail (pins tail) (edge 1) (ghost nil)
                           (a (mv-nth 0 (s14-native-observed-rise (s14-native-cold powerup) (list 0 rx))))
                           (b (mv-nth 0 (s14-native-observed-rise (s14-native-cold powerup) '(0 1))))))
         :in-theory (union-theories '(acl2::stories260k-board-run-from-reset s14-native-phase-has-output-triple
                   mv-nth (:e mv-nth) (:e zp) (:e bitp) (:e binary-+) (:e cons))
                   (theory 'minimal-theory))
         :do-not-induct t)))

; The service prior ranges over arbitrary cold register contents. The fitted
; initializer governs the reset boundary and initial UART pad. No reset
; sample is inserted into the physical service runner.
(defun stories260k-run-from-configured-powerup (powerup fall-first rows)
  (let ((pins (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first))))
    (sv::s14-physical-history pins (sv::s14-native-cold powerup) nil 0)))
(local (defthmd s14-pu-projected-inputs-are-legal
  (implies (and (s14-pu-rows-p rows) (s14-pu-q-p q))
    (tp-pins-p (s14-pu-raw-pins rows q)))
  :hints (("Goal" :induct (s14-pu-raw-pins rows q)
           :in-theory (e/d (s14-pu-raw-pins s14-pu-row-p s14-pu-rows-p tp-pins-p)
                         (bitp s14-pu-net s14-pu-q-p s14-pu-tick))))))
(local (defthmd s14-pu-first-raw-pins
 (implies (consp rows)
   (equal (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first))
          (cons (list 0 (cadddr (car rows))) (cdr (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first))))))
 :hints (("Goal" :expand ((s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first)))
          :in-theory (union-theories '(endp s14-pu-first-service-edge-has-reset cdr-cons)
                                     (theory 'minimal-theory))))))

(local (defthmd s14-pu-exact-reset-match
 (implies (and (equal pins (cons (list 0 rx) tail))
               (equal (car records) '(((:uart-tx . 1)) ((:reset))))
               (consp records)
               (tp-v2-matches tail (cdr records) 1 rom (tp-reset)))
   (tp-v2-matches pins records 0 rom (tp-reset)))
 :hints (("Goal" :expand ((:free (initial) (tp-v2-matches (cons (list 0 rx) tail) records 0 rom initial)))
           :in-theory (union-theories '(tp-cycle tp-v2-mixed-and-non-read-effects-are-exact
             (:e tp-reset) (:e tp-get) (:e tp-tx-pin) (:e tp-v2-read-batch-p) (:e tp-v2-effects-okp)
             true-listp len mv-nth (:e mv-nth) (:e zp) (:e not) (:e equal) (:e binary-+)
             (:e car) (:e cdr) (:e len) (:e true-listp) endp car-cons cdr-cons)
             (theory 'minimal-theory))))))

(local (defthmd s14-pu-raw-nonempty-refines
 (implies (and (s14-pu-rows-p rows) (consp rows))
   (let* ((pins (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first)))
          (records (stories260k-run-from-configured-powerup powerup fall-first rows)))
     (tp-v2-matches pins records 0 (stories260k-fixed-rom) (tp-reset))))
 :hints (("Goal" :use ((:instance s14-pu-projected-inputs-are-legal (q (s14-pu-before-first-rise fall-first)))
                       s14-pu-first-raw-pins
                       (:instance sv::s14-pu-real-first-rx-gives-the-same-records
                           (sv::tail (cdr (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first))))
                           (sv::rx (cadddr (car rows))) (sv::powerup powerup))
                       (:instance stories260k-inference-only
                           (history (cdr (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first)))))
                       (:instance s14-pu-exact-reset-match (rom (stories260k-fixed-rom))
                           (records (stories260k-run-from-configured-powerup powerup fall-first rows))
                           (pins (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first)))
                           (rx (cadddr (car rows)))
                           (tail (cdr (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first))))))
          :expand ((s14-pu-rows-p rows)
                   (tp-pins-p (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first))))
          :in-theory (union-theories '(s14-pu-initial-q-valid stories260k-run-from-configured-powerup
                           s14-pu-row-p endp car-cons cdr-cons)
                                    (theory 'minimal-theory))
          :do-not-induct t))))

(defthm stories260k-inference-only-from-configured-powerup
  (implies (s14-pu-rows-p rows)
    (let* ((pins (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first)))
           (records (stories260k-run-from-configured-powerup powerup fall-first rows)))
      (and (equal (s14-pu-pad-before-first-rise fall-first tx-powerup) 1)
           (or (not (consp pins)) (equal (caar pins) 0))
           (tp-v2-matches pins records 0 (stories260k-fixed-rom) (tp-reset)))))
  :rule-classes nil
  :hints (("Goal" :cases ((consp rows))
           :use (s14-pu-raw-nonempty-refines s14-pu-first-raw-pins)
           :in-theory (union-theories '(s14-pu-asynchronous-reset-holds-tx-idle-before-clocking car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)
          ("Subgoal 2" :in-theory (union-theories '(s14-pu-asynchronous-reset-holds-tx-idle-before-clocking s14-pu-raw-pins
                       stories260k-run-from-configured-powerup sv::s14-physical-history tp-v2-matches
                       endp (:e not)) (theory 'minimal-theory)))))
