(in-package "SV")
(include-book "uart-bridge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "uart-2622011" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; Each composition uses two previously proved equalities. The evaluator
; for the entire block is disabled here. No checkpoint is an assumption.
(in-theory (disable a644-block a644-sweep a644-sample a644-input a644-phase
                    (:executable-counterpart a644-block)
                    (:executable-counterpart a644-sweep)))

(local
 (defthm a644-through-36000
   (equal (a644-block 36000 *a644-origin*) *a644-36000*)
   :hints (("Goal" :use (a644-link-12000 a644-link-36000
                         (:instance a644-join (n 12000) (m 24000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-250000
   (equal (a644-block 250000 *a644-origin*) *a644-250000*)
   :hints (("Goal" :use (a644-through-36000 a644-link-250000
                         (:instance a644-join (n 36000) (m 214000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-500000
   (equal (a644-block 500000 *a644-origin*) *a644-500000*)
   :hints (("Goal" :use (a644-through-250000 a644-link-500000
                         (:instance a644-join (n 250000) (m 250000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-750000
   (equal (a644-block 750000 *a644-origin*) *a644-750000*)
   :hints (("Goal" :use (a644-through-500000 a644-link-750000
                         (:instance a644-join (n 500000) (m 250000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-1000000
   (equal (a644-block 1000000 *a644-origin*) *a644-1000000*)
   :hints (("Goal" :use (a644-through-750000 a644-link-1000000
                         (:instance a644-join (n 750000) (m 250000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-1250000
   (equal (a644-block 1250000 *a644-origin*) *a644-1250000*)
   :hints (("Goal" :use (a644-through-1000000 a644-link-1250000
                         (:instance a644-join (n 1000000) (m 250000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-1500000
   (equal (a644-block 1500000 *a644-origin*) *a644-1500000*)
   :hints (("Goal" :use (a644-through-1250000 a644-link-1500000
                         (:instance a644-join (n 1250000) (m 250000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-1750000
   (equal (a644-block 1750000 *a644-origin*) *a644-1750000*)
   :hints (("Goal" :use (a644-through-1500000 a644-link-1750000
                         (:instance a644-join (n 1500000) (m 250000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-2000000
   (equal (a644-block 2000000 *a644-origin*) *a644-2000000*)
   :hints (("Goal" :use (a644-through-1750000 a644-link-2000000
                         (:instance a644-join (n 1750000) (m 250000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-2250000
   (equal (a644-block 2250000 *a644-origin*) *a644-2250000*)
   :hints (("Goal" :use (a644-through-2000000 a644-link-2250000
                         (:instance a644-join (n 2000000) (m 250000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-2450000
   (equal (a644-block 2450000 *a644-origin*) *a644-2450000*)
   :hints (("Goal" :use (a644-through-2250000 a644-link-2450000
                         (:instance a644-join (n 2250000) (m 200000)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-2606800
   (equal (a644-block 2606800 *a644-origin*) *a644-2606800*)
   :hints (("Goal" :use (a644-through-2450000 a644-link-2606800
                         (:instance a644-join (n 2450000) (m 156800)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-2606875
   (equal (a644-block 2606875 *a644-origin*) *a644-2606875*)
   :hints (("Goal" :use (a644-through-2606800 a644-link-2606875
                         (:instance a644-join (n 2606800) (m 75)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(local
 (defthm a644-through-2622011
   (equal (a644-block 2622011 *a644-origin*) *a644-2622011*)
   :hints (("Goal" :use (a644-through-2606875 a644-link-2622011
                         (:instance a644-join (n 2606875) (m 15136)
                                    (s *a644-origin*)))))
   :rule-classes nil))

(defthm a644-serial-run-completes
  (equal (a644-finished (a644-block 2622011 *a644-origin*)) 2622011)
  :hints (("Goal" :use (a644-through-2622011)))
  :rule-classes nil)

(defthm a644-every-clock
  (let* ((s (a644-block i *a644-origin*))
         (next (a644-block (1+ i) *a644-origin*)))
    (implies (and (natp i) (< i 2622011))
             (and (equal (car s) :passed)
                  (equal (car (third s)) i)
                  (equal (car next) :passed)
                  (equal (a644-sample i (a644-inputs-at s next) (list (a644-low s))
                                      (fourth s) (fifth s)) nil))))
  :hints (("Goal"
           :use (a644-serial-run-completes
                 (:instance a644-prefix-ok (n 2622011) (s *a644-origin*))
                 (:instance a644-prefix-ok (n 2622011) (i (+ 1 i)) (s *a644-origin*))
                 (:instance a644-join (n i) (m 1) (s *a644-origin*))
                 (:instance a644-checked-step (s (a644-block i *a644-origin*)))
                 (:instance a644-running-time (s *a644-origin*)))
           :in-theory (enable a644-finished)
           :do-not-induct t))
  :rule-classes nil)

; Physical handshake and state conclusions. No hypothesis about a
; transaction, an internal signal, or the outcome of the run.
(defthm a644-uart-to-miss
  (let* ((s (a644-block i *a644-origin*))
         (next (a644-block (1+ i) *a644-origin*))
         (ins (a644-inputs-at s next))
         (obs (list (a644-low s))))
    (implies (and (natp i) (<= *a644-start* i) (< i *a644-issue*))
             (and (a644-earlier i ins obs)
                  (implies (<= *a644-selection* i)
                           (a644-launch (- i *a644-selection*) ins obs)))))
  :hints (("Goal" :use (a644-every-clock
                    (:instance a644-sample-launch
                      (ins (a644-inputs-at (a644-block i *a644-origin*)
                                           (a644-block (1+ i) *a644-origin*)))
                      (obs (list (a644-low (a644-block i *a644-origin*))))
                      (ledger (fourth (a644-block i *a644-origin*)))
                      (owners (fifth (a644-block i *a644-origin*)))))
                  :do-not-induct t))
  :rule-classes nil)

(defthm a644-uart-to-drain
  (let* ((s (a644-block i *a644-origin*))
         (next (a644-block (1+ i) *a644-origin*))
         (ins (a644-inputs-at s next))
         (obs (list (a644-low s)))
         (k (- i *a644-issue*))
         (phase (d491-phase k *a644-c* *a644-d*)))
    (implies (and (natp i) (<= *a644-issue* i) (<= i (+ 10 *a644-reply*)))
             (and (d491-station k (- (* 2 k)) *a644-c* *a644-d*
                                6 0 589 0 6 0 *a644-word* obs)
                  (d491-snapshot phase 0 (d491-age k *a644-c* 589) 0 obs)
                  (implies (equal i *a644-clear-edge*) (d491-public 0 obs))
                  (implies (< i (+ 10 *a644-reply*))
                           (and (d491-transfer k (- (* 2 k)) *a644-c* *a644-d* obs)
                                (a644-service k ins obs)
                                (d491-handshakes phase (d491-pulse k *a644-c*)
                                                 (d491-pulse k *a644-d*) 0 obs))))))
  :hints (("Goal" :use (a644-every-clock
                    (:instance a644-sample-drain
                      (ins (a644-inputs-at (a644-block i *a644-origin*)
                                           (a644-block (1+ i) *a644-origin*)))
                      (obs (list (a644-low (a644-block i *a644-origin*))))
                      (ledger (fourth (a644-block i *a644-origin*)))
                      (owners (fifth (a644-block i *a644-origin*)))))
                  :do-not-induct t))
  :rule-classes nil)
