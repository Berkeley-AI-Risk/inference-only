; The delayed fault bit in the authenticated fit14 cursor and its actual edge.
(in-package "SV")

(include-book "native-reset-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-observed" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-core-delayed-fault (registers)
  (s14-native-state-slice '("core" . "fault") 1 0 registers))

(local
 (defthmd s14-fault-low-slice
   (implies (4vec-p value)
     (equal (4vec-part-select 0 1 value) (4vec-concat 1 value 0)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-concat 4vec-zero-ext
                     4vec-rsh 4vec-shift-core 2vec-p 2vec->val 2vec
                     4vec 4vec-p 4vec->upper 4vec->lower)
            :do-not-induct t))))

(local
 (defthmd s14-fault-low-term
   (equal (svex-eval (s14-public-limit-term 1 term) env)
          (4vec-concat 1 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval
                     svexlist-eval svex-apply)))))

(local
 (defthmd s14-fault-register-variable
   (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
   :hints (("Goal" :in-theory (enable svex-eval)))))

(defthmd s14-fault-cursor-slot-is-the-previous-term
  (equal (nth 1 (m5d-vg-cursor-view env))
         (svex-eval (s14-public-previous-term '("fault" ("core" . "fault") 1)) env))
  :hints (("Goal"
    :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields nth
         car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e zp) (:e binary-+))
      (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-fitted-delayed-fault-is-cursor-field-one
  (equal (s14-core-delayed-fault prior) (nth 1 (m5d-vg-cursor-view prior)))
  :hints (("Goal"
    :in-theory (union-theories '(s14-core-delayed-fault s14-native-state-slice
         s14-fault-cursor-slot-is-the-previous-term s14-public-previous-term
         s14-fault-low-slice s14-fault-low-term s14-fault-register-variable
         s14-public-register-key 4vec-p-of-svex-env-lookup (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t)))

(local
 (defthmd s14-fault-is-the-second-reset-engine-field
   (equal (nth 1 (s14-select-native-state *s14-fitted-engine-reset-fields* registers))
          (s14-core-delayed-fault registers))
   :hints (("Goal"
     :in-theory (union-theories '(s14-select-native-state s14-core-delayed-fault
          nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e zp)
          (:e binary-+) (:e nfix))
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-qualified-reset-clears-the-fitted-core-fault
  (implies (bitp rx)
    (equal (s14-core-delayed-fault (s14-public-native-high prior 0 rx)) 0))
  :hints (("Goal"
    :use (s14-fitted-cursor-and-iterative-engines-are-idle-after-reset
          (:instance s14-fault-is-the-second-reset-engine-field
            (registers (s14-public-native-high prior 0 rx))))
    :in-theory (union-theories '(s14-public-native-high s14-reset-state-actual (:e nth))
       (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-compulsory-reset-clears-the-core-fault-from-arbitrary-powerup
  (equal (s14-core-delayed-fault
           (s14-public-native-high (s14-native-cold powerup) 0 1))
         0)
  :hints (("Goal"
    :use ((:instance s14-qualified-reset-clears-the-fitted-core-fault
           (prior (s14-native-cold powerup)) (rx 1)))
    :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))

(defthmd s14-real-rising-fault-is-the-delayed-successor
  (implies (and (bitp rst) (bitp rx))
    (equal (svex-eval (s14-public-risen-term '("fault" ("core" . "fault") 1))
                      (s14-public-native-base rst rx prior))
           (s14-core-delayed-fault (s14-public-native-high prior rst rx))))
  :hints (("Goal"
    :use ((:instance s14-public-fitted-register-on-the-real-rising-edge
            (name '("core" . "fault"))))
    :in-theory (union-theories '(s14-public-risen-term s14-fault-low-term
         s14-core-delayed-fault s14-native-state-slice s14-fault-low-slice
         s14-public-register-key 4vec-p-of-svex-env-lookup (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not-induct t)))

(local
 (defthmd s14-original-cursor-target-leaves-fault-zero
   (equal (nth 1 (acl2::m5d-pc-target pc age i j k ell pos limit)) 0)
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-pc-target nth car-cons cdr-cons
          (:e equal) (:e zp) (:e binary-+) (:e car) (:e cdr))
       (theory 'minimal-theory))
     :do-not-induct t))))

; The scheduler target includes both continuing and retiring running edges.
(defthmd s14-certified-running-clock-keeps-the-fitted-core-fault-clear
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
         (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (bitp rx)
                  (equal view (list 1 0 pc age i j k ell pos limit))
                  (s14-progress-domain view)
                  (m5d-vg-uncancelled prior rx)
                  (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior)))
      (equal (s14-core-delayed-fault (s14-public-native-high prior 1 rx)) 0)))
  :hints (("Goal"
    :use ((:instance m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-fitted-delayed-fault-is-cursor-field-one
         s14-original-cursor-target-leaves-fault-zero)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
