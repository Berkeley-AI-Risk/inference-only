; Keep the physical states, saved operands and observations on one reset history.
(in-package "SV")

(include-book "native-joint-v2-saved-fetch-bank-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-ordinary-fetch-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-b-nonrunning"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-b-running"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-slot-retained-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-v2-complete-prefix-p (powerup prefix)
  (let ((rom (acl2::stories260k-fixed-rom)))
    (and (s14-v2-prefix-state-p :x 0 rom nil prefix)
         (s14-v2-prefix-storage-origin-p :x powerup prefix)
         (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
         (s14-v2-qualified-scalar-past-list-p *s14-effect-banks* powerup prefix)
         (s14-v2-fetch-has-the-literal-entry-prefix-p powerup prefix)
         (s14-v2-saved-fetch-bank-inputs-p powerup prefix)
         (s14-v2-saved-ordinary-fetch-words-p prefix)
         (s14-v2-literal-prefix-retains-the-token-p prefix)
         (s14-v2-prefix-retains-known-b-p powerup prefix)
         (s14-v2-prefix-keeps-the-issued-operands-p rom prefix))))

(defthmd s14-v2-compulsory-reset-establishes-the-complete-prefix
  (s14-v2-complete-prefix-p powerup (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal"
    :use ((:instance s14-v2-prefix-state-starts-at-the-compulsory-fitted-reset
             (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil))
          (:instance s14-v2-prefix-after-reset-starts-the-literal-storage-history (bank :x))
          (:instance s14-v2-compulsory-reset-has-all-qualified-scalar-histories (banks *s14-effect-banks*))
          s14-v2-the-compulsory-reset-has-no-recorded-fetch-prefix
          s14-v2-no-saved-fetch-bank-inputs-after-compulsory-reset
          s14-v2-reset-has-no-saved-ordinary-fetch-words
          s14-v2-compulsory-reset-establishes-the-retained-token-invariant
          s14-compulsory-reset-establishes-the-literal-retained-b-history
          (:instance s14-v2-compulsory-reset-has-no-issued-slot-to-retain
             (rom (acl2::stories260k-fixed-rom))))
    :in-theory (union-theories '(s14-v2-complete-prefix-p (:e assoc-equal) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-v2-clock-providers-p (powerup pins prefix)
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & past) prefix)
       (rx (cadr pins))
       (age (nfix (acl2::tp-get :age ref)))
       (running (equal (acl2::m5ds-phase pins ref) :run)))
    (and (s14-v2-prefix-selected-clock-data-p pins rom prefix)
         (s14-v2-selected-current-issue-operands-p pins rom prefix)
         (implies (and running (or (equal age 0) (equal age 1)))
           (s14-reached-fetch-bank-clock-input-list-p *s14-fetch-history-banks* past powerup rx))
         (implies (and running (s14-scratch-original-write-clock rom ref))
           (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                  (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))))

(defthmd s14-v2-qualified-clock-data-gives-running-known-words
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & &) prefix))
    (implies (and (s14-v2-prefix-state-p :x 0 rom nil prefix)
                  (s14-v2-prefix-selected-clock-data-p pins rom prefix)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (m5d-vg-known-words (s14-public-native-base 1 (cadr pins) prior))))
  :hints (("Goal"
    :use ((:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins pins) (acl2::s (car (cddddr prefix))))
          (:instance s14-actual-joined-clock-discharges-arithmetic-health-and-successor-masks
             (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil)
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
             (marks (cadr (cddddr prefix))) (defined (caddr (cddddr prefix)))
             (past (caddr (cddddr (cddddr prefix))))
             (intake (let ((fetch (car (cddddr (cddddr prefix)))))
                       (list (car fetch) (car (cddddr fetch)) (cadr (cddddr fetch)))))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-v2-prefix-selected-clock-data-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-v2-the-complete-prefix-has-an-exclusive-reference-owner
   (implies (s14-v2-prefix-state-p :x 0 (acl2::stories260k-fixed-rom) nil prefix)
     (acl2::m5ds-exclusive-reference-owner-p (car (cddddr prefix))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
           s14-joint-defined-scratch-p car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-each-clock-with-its-checked-providers-preserves-the-complete-prefix
  (let* ((rom (acl2::stories260k-fixed-rom))
         (next (s14-v2-prefix-clock :x pins rom prefix)))
    (implies (and (s14-v2-complete-prefix-p powerup prefix)
                  (equal pins (list (car pins) (cadr pins)))
                  (bitp (car pins)) (bitp (cadr pins))
                  (s14-v2-clock-providers-p powerup pins prefix))
      (s14-v2-complete-prefix-p powerup next)))
  :hints (("Goal"
    :use ((:instance s14-v2-prefix-clock-qualifies-the-record-and-preserves-the-state
             (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil))
          (:instance s14-v2-prefix-clock-retains-the-exact-reached-scratch-history (bank :x))
          (:instance s14-v2-the-next-checked-pin-retains-all-qualified-scalar-histories
             (banks *s14-effect-banks*) (probe 0) (tape nil))
          (:instance s14-v2-a-qualified-bank-list-supplies-each-scalar-history
             (banks *s14-effect-banks*) (bank :b))
          (:instance s14-v2-a-qualified-bank-list-supplies-each-scalar-history
             (banks *s14-effect-banks*) (bank :token))
          s14-v2-the-complete-prefix-has-an-exclusive-reference-owner
          s14-v2-the-next-pin-keeps-the-saved-fetch-at-its-actual-history-endpoint
          s14-v2-the-next-pin-retains-the-bank-inputs-of-the-saved-fetches
          (:instance s14-v2-preserve-the-known-ordinary-words-from-the-actual-first-fetch
             (probe 0) (tape nil))
          (:instance s14-v2-the-next-checked-pin-preserves-the-retained-token (probe 0) (tape nil))
          s14-v2-qualified-clock-data-gives-running-known-words
          (:instance s14-v2-nonrunning-pins-retain-the-known-literal-b-history
             (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil))
          (:instance s14-v2-running-clock-with-qualified-scalar-b-past-retains-the-known-b-history
             (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil))
          (:instance s14-v2-next-literal-clock-retains-the-checked-issue-data
             (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil)))
    :in-theory (union-theories '(s14-v2-complete-prefix-p s14-v2-clock-providers-p
          s14-v2-qualified-scalar-past-p
          (:e assoc-equal) (:e member-equal) (:e natp) (:e equal)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
