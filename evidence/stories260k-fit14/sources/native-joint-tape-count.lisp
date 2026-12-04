(in-package "SV")
(include-book "native-joint-tape-port" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-permit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-tape-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-public-busy" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-logical-tape-counts-agree (prior ref)
  (let ((mode (s14-fitted-public-mode prior)))
    (and (equal (caddr mode) (len (acl2::tp-get :tape ref)))
         (equal (cadddr mode) (nfix (acl2::tp-get :cached ref))))))

(local
 (defthmd s14-zero-clear-selects-zero-even-with-an-unknown-operand
   (equal (4vec-? 0 word 0) 0)
   :hints (("Goal"
     :in-theory (union-theories '(4vec-? 3vec-? (:e 4vec-?) (:e 3vec-?)
                    (:e 3vec-fix) (:e 4vec-fix) (:e 4vec->lower) (:e 4vec->upper) (:e equal))
                 (theory 'minimal-theory))))))

(local
 (defthmd s14-released-clear-zeros-the-fitted-tape-counts
   (let ((next (s14-public-native-high prior 1 rx)))
     (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                   (equal (svex-env-lookup "chip/service/n216_7"
                                           (s14-public-native-pre prior 1 rx)) 0))
       (and (equal (caddr (s14-fitted-public-mode next)) 0)
            (equal (cadddr (s14-fitted-public-mode next)) 0))))
   :hints (("Goal"
     :use ((:instance s14-real-tape-counters-advance-from-the-actual-sampled-controls (rst 1)))
     :in-theory (union-theories '(s14-fitted-public-mode s14-public-cache-view
          s14-zero-clear-selects-zero-even-with-an-unknown-operand
          (:e loghead) (:e logior) (:e 4vec-?) (:e 4vec-concat) (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-tape-original-phase-is-reset-exactly-on-reset-pins
   (equal (equal (acl2::m5ds-phase pins ref) :reset) (not (equal (car pins) 1)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5ds-phase (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joint-cancelled-clock-has-zero-tape-and-cache-counts
  (let* ((rst (car pins))
         (rx (cadr pins))
         (next (s14-public-native-high prior rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (member-eq (acl2::m5ds-phase pins ref) '(:reset :clear)))
      (s14-logical-tape-counts-agree next next-ref)))
  :hints (("Goal"
    :cases ((equal (car pins) 0))
    :use (s14-original-length-and-cache-follow-clear-append-and-commit
          s14-tape-original-phase-is-reset-exactly-on-reset-pins
          s14-joint-released-command-observes-reset-and-the-original-clear-permit
          (:instance s14-released-clear-zeros-the-fitted-tape-counts (rx (cadr pins)))
          (:instance s14-physical-owner-mode-is-empty-after-qualified-reset
            (old prior) (rx (cadr pins))))
    :in-theory (union-theories '(s14-logical-tape-counts-agree s14-joint-service-sample-ready
          s14-reset-state-actual s14-public-native-high s14-native-observed-rise
          member-eq member-equal bitp (:e equal) (:e car) (:e cdr) car-cons cdr-cons
          (:e mv-nth) mv-nth (:e binary-+) (:e zp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-joint-a-physical-commit-is-within-the-admitted-tape-length
   (implies (and (s14-joint-service-agrees rom prior phase ref)
                 (s14-joint-service-sample-ready pins rom prior ref)
                 (m5ds-source-commit pins rom ref))
     (<= (s14-physical-owner-field :length prior) 128))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
     :in-theory (union-theories '(m5ds-source-commit s14-joint-service-sample-ready
           s14-fitted-old-busy-and-length-match s14-native-legal-control-statep
           s14-mode-valid s14-fitted-public-mode (:e car) (:e cdr)
           car-cons cdr-cons (:e equal) (:e <))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joint-clock-keeps-the-source-logical-tape-and-cache-counts
  (let* ((rst (car pins))
         (rx (cadr pins))
         (next (s14-public-native-high prior rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (s14-logical-tape-counts-agree prior ref))
      (s14-logical-tape-counts-agree next next-ref)))
  :hints (("Goal"
    :cases ((member-eq (acl2::m5ds-phase pins ref) '(:reset :clear)))
    :use (s14-joint-cancelled-clock-has-zero-tape-and-cache-counts
          s14-tape-original-phase-is-reset-exactly-on-reset-pins
          s14-original-length-and-cache-follow-clear-append-and-commit
          s14-joint-released-command-observes-reset-and-the-original-clear-permit
          s14-joint-noncancelled-command-samples-the-literal-source-done
          s14-joint-noncancelled-command-samples-the-original-tape-write
          s14-joint-a-physical-commit-is-within-the-admitted-tape-length
          s14-legal-fitted-prior-state-has-a-seven-bit-raw-cache-count
          (:instance acl2::m5ds-phase-append-has-admitted-length (acl2::pins pins) (acl2::s ref))
          (:instance s14-typed-tape-clock-increments-length-and-retains-the-logical-cache-count
            (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-logical-tape-counts-agree s14-joint-service-sample-ready
          s14-fitted-public-mode member-eq member-equal bitp (:e equal) (:e car) (:e cdr)
          car-cons cdr-cons (:e <) (:e binary-+))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal 2"
    :in-theory (union-theories '(s14-logical-tape-counts-agree s14-joint-service-sample-ready
          acl2::m5ds-phase s14-fitted-public-mode member-eq member-equal bitp
          (:e equal) (:e car) (:e cdr) car-cons cdr-cons (:e <) (:e binary-+))
       (theory 'minimal-theory)))))
