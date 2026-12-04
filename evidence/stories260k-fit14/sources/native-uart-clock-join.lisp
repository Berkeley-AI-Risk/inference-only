(in-package "SV")
(include-book "native-uart-front-sync" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-unowned-done" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-model-completion" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-original-cycle-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local
 (defthmd s14-literal-original-release-chooses-run-on-a-live-nonclear-command
   (implies (not (acl2::tp-get :tx s))
     (iff (equal (acl2::m5ds-phase (list 1 rx) s) :run)
          (and (acl2::tp-get :plan s) (not (s14-clear-frame-p (s14-m1-received-frame s))))))
   :hints (("Goal"
     :use ((:instance s14-m1-clear-dispatch (frame (s14-m1-received-frame s))))
     :in-theory (union-theories '(acl2::m5ds-phase acl2::m5ds-frame s14-m1-received-frame
          mv-nth (:e mv-nth) (:e car) (:e cdr) car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-uart-owner-cut-supplies-the-exact-original-cycle-completion
   (let ((metadata (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
     (implies (and (not (acl2::tp-get :tx s))
                   (s14-uart-m1-serial-owner-cut prior 1 rx rom s))
       (equal (svex-env-lookup "done" metadata)
              (if (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s)) 1 0))))
   :hints (("Goal"
     :use (s14-literal-original-release-chooses-run-on-a-live-nonclear-command
           s14-prepared-original-terminal-commit-supplies-the-literal-uart-winner
           (:instance acl2::m5ds-original-cycle-commits-exactly-its-running-engine
             (acl2::pins (list 1 rx)) (acl2::edge edge) (acl2::rom rom) (acl2::s s)))
     :in-theory (union-theories '(s14-uart-m1-serial-owner-cut (:e equal) (:e car) (:e cdr)
                                  (:e consp) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-released-native-serial-owner-cut-follows-from-the-active-engine-inputs
   (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                 (s14-uart-m1-state-and-phase-agree prior phase s)
                 (not (acl2::tp-get :tx s))
                 (s14-uart-m1-live-owner-inputs prior 1 rx rom s))
     (s14-uart-m1-serial-owner-cut prior 1 rx rom s))
   :hints (("Goal"
     :use ((:instance s14-uart-engine-supplies-terminal-information-only-while-it-owns-the-clock
              (rst 1)))
     :in-theory (union-theories '(s14-uart-m1-state-and-phase-agree (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-released-fit14-clock-refines-both-original-uart-directions
  (let* ((pins (list 1 rx))
         (next (s14-public-native-high prior 1 rx))
         (next-s (mv-nth 0 (acl2::tp-cycle pins edge rom s)))
         (base (s14-public-native-base 1 rx prior))
         (phase-next (s14-uart-ghost-next (s14-fitted-transmitter-view prior) phase
                                         (s14-fitted-uart-word base))))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (acl2::m5ds-exclusive-reference-owner-p s)
                  (s14-uart-m1-state-and-phase-agree prior phase s)
                  (s14-native-front-agrees-with-original prior s)
                  (equal (car (s14-fitted-public-mode prior))
                         (if (acl2::tp-get :plan s) 1 0))
                  (implies (not (acl2::tp-get :tx s))
                    (s14-uart-m1-live-owner-inputs prior 1 rx rom s)))
       (and (s14-uart-m1-state-and-phase-agree next phase-next next-s)
            (s14-native-front-agrees-with-original next next-s)
            (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior 1 rx))
                   (acl2::tp-tx-pin (acl2::tp-get :tx next-s))))))
  :hints (("Goal"
    :cases ((acl2::tp-get :tx s))
    :use (s14-released-native-serial-owner-cut-follows-from-the-active-engine-inputs
          s14-uart-owner-cut-supplies-the-exact-original-cycle-completion
          s14-reached-original-transmission-has-no-completion-on-either-machine
          s14-release-clock-preserves-the-original-full-receiver-and-parser
          (:instance s14-uart-m1-one-clock-supplies-real-next-phase-and-pin (pins (list 1 rx))))
    :in-theory (union-theories '((:e bitp) (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
