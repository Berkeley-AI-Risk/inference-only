; Close the actual B-latch qualification at each reached running clock.
(in-package "SV")

(include-book "native-joint-retained-b-history" :dir :fit14-running-b-foundation
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-b-fetch-strobe" :dir :fit14-running-b-strobe
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-issue-b" :dir :fit14-running-b-foundation
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-ordinary-fetch-clock-sources" :dir :fit14-ordinary-fetch
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-running-storage-case" :dir :fit14-ordinary-fetch
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-terminal-readiness" :dir :fit14-ordinary-fetch
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-reached-fetch" :dir :fit14-running-b-foundation
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(local
 (defthmd s14-a-store-one-hot-mask-has-no-b-read-bit
   (let ((mask (s14-effect-store-one-hot i)))
     (and (natp mask)
          (equal (logbit (s14-scheduled-scratch-strobe-bit :b nil) mask) 0)))
   :hints (("Goal" :cases ((equal (nfix i) 0) (equal (nfix i) 1)
                          (equal (nfix i) 2) (equal (nfix i) 3))
     :in-theory (enable s14-effect-store-one-hot logbit
                        bitops::logbitp-of-ash-out-of-range
                        (:e ash) (:e logbitp) (:e s14-scheduled-scratch-strobe-bit))))))

(local
 (defthmd s14-the-aligned-terminal-clock-disables-the-b-read-strobe
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                 (bitp rx)
                 (s14-event-cursor-can-complete (m5d-vg-cursor-view prior)))
     (equal (car (s14-scalar-clock-word :b prior 1 rx)) 0))
   :hints (("Goal"
     :use ((:instance s14-aligned-terminal-service-clock-connects-the-real-done-wire-to-source-commit
              (edge 0))
           (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1))
           (:instance s14-measured-terminal-retirement-writes-best-and-holds-the-other-eight-scalars
              (bank :b) (rst 1)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
           s14-native-legal-control-statep s14-aligned-terminal-service-clockp
           (:e assoc-equal) (:e bitp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-no-running-nonfetch-clock-asserts-the-real-b-read
  (let ((age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (bitp rx)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (not (member-equal age '(0 1))))
      (equal (car (s14-scalar-clock-word :b prior 1 rx)) 0)))
  :hints (("Goal"
    :cases ((s14-event-cursor-can-complete (m5d-vg-cursor-view prior))
            (s14-scratch-original-write-clock rom ref))
    :use (s14-the-aligned-terminal-clock-disables-the-b-read-strobe
          (:instance s14-aligned-running-write-clock-has-the-original-instruction-mask
            (pins (list 1 rx)))
          (:instance s14-a-store-one-hot-mask-has-no-b-read-bit
            (i (nth (if (equal (nth 7 (m5d-vg-cursor-view prior)) 4) 2 1)
                    (s14-effect-store-site (nth 2 (m5d-vg-cursor-view prior))))))
          (:instance s14-a-binary-observed-storage-mask-supplies-the-actual-scalar-port-strobes
            (bank :b) (rst 1))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (pins (list 1 rx)))
          (:instance s14-aligned-nonfetch-nonwrite-clock-is-interior-or-offslot (pins (list 1 rx)))
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1))
          (:instance s14-measured-parked-and-quiet-clocks-disable-the-nine-fitted-scalar-ports
            (bank :b) (rst 1))
          (:instance s14-measured-other-engine-age-disables-the-nine-scalar-ports
            (bank :b) (pc (nth 2 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-native-legal-control-statep (:e assoc-equal) (:e bitp) (:e equal)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-running-literal-b-read-follows-the-original-fetch-schedule
  (b* ((age (nfix (acl2::tp-get :age ref)))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (ce (svex-eval (s14-B-fetch-enable) (s14-public-native-base 1 rx prior))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (bitp rx) (s14-native-non-exp-cursor-status-state-known prior))
      (and (bitp ce)
           (equal ce (if (and (member-equal age '(0 1))
                              (member-eq :b (s14-operand-fetch-banks-at-age pc age)))
                         1 0)))))
  :hints (("Goal"
    :cases ((equal (nfix (acl2::tp-get :age ref)) 0)
            (equal (nfix (acl2::tp-get :age ref)) 1))
    :use (s14-a-reached-fetch-reads-b-exactly-when-the-original-source-list-selects-it
          s14-no-running-nonfetch-clock-asserts-the-real-b-read
          (:instance s14-retained-b-enable-is-the-measured-scalar-b-read (rst 1)))
    :in-theory (union-theories '(member-equal (:e bitp) (:e equal) (:e endp)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-running-selected-b-contact-is-the-original-marked-scalar
  (b* ((tape (acl2::tp-get :tape ref))
       (ram (acl2::tp-get :ram ref))
       (env (s14-public-native-base 1 rx prior))
       (source (svex-eval (s14-B-issue-input t) env)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-scalar-literal-history-state-p :b prior ref marks rom tape)
                  (equal (svex-eval (s14-B-fetch-enable) env) 1))
      (and (acl2::s14-word-defined '(:b) marks)
           (equal source (loghead (s14-scalar-m1-width :b) (acl2::tp-read '(:b) ram rom tape)))
           (integerp source))))
  :hints (("Goal"
    :use (s14-running-literal-b-read-follows-the-original-fetch-schedule
          (:instance s14-ordinary-fetch-running-decode-selects-the-literal-source (bank :b))
          (:instance s14-ordinary-fetch-original-source-has-its-old-definition-mark
            (arg '(:b)) (pins (list 1 rx)))
          (:instance s14-ordinary-fetch-scalar-key-is-its-bank
            (bank :b) (env (cadr (acl2::s14-cold-current-decode ref))))
          (:instance s14-issue-b-capture-input-is-the-actual-scalar-b-q (rst 1)))
    :in-theory (union-theories '(s14-scalar-literal-history-state-p
          s14-native-defined-scalar-agrees (:type-prescription acl2::loghead-type)
          member-equal (:e assoc-equal) (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-running-pins-retain-the-known-literal-b-history
  (b* (((list prior & & & ref & & & & & &) prefix)
       (rx (cadr pins)))
    (implies (and (bitp rx)
                  (equal pins (list (car pins) rx))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (s14-scalar-literal-history-state-p :b prior ref scalar-marks rom (acl2::tp-get :tape ref))
                  (s14-v2-prefix-retains-known-b-p powerup prefix))
      (s14-v2-prefix-retains-known-b-p powerup (s14-v2-prefix-clock bank pins rom prefix))))
  :hints (("Goal"
    :use (s14-selected-b-on-the-current-literal-pin-extends-the-same-retained-history
          (:instance acl2::m5ds-phase-run-has-old-busy
            (acl2::pins pins) (acl2::s (car (cddddr prefix))))
          (:instance s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
            (prior (car prefix)))
          (:instance s14-running-literal-b-read-follows-the-original-fetch-schedule
            (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))) (rx (cadr pins)))
          (:instance s14-running-selected-b-contact-is-the-original-marked-scalar
            (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
            (rx (cadr pins)) (marks scalar-marks)))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-the-scalar-and-retained-b-prefixes-reach-the-same-physical-state
   (equal (car (s14-fitted-scalar-service-prefix past edge rom prior phase ref marks))
          (s14-B-history-actual-state prior past))
   :hints (("Goal"
     :induct (s14-fitted-scalar-service-prefix past edge rom prior phase ref marks)
     :in-theory (union-theories '(s14-fitted-scalar-service-prefix
           s14-B-history-actual-state endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-v2-running-clock-with-qualified-scalar-b-past-retains-the-known-b-history
  (b* (((list & & & & ref & & & & & past) prefix)
       (after-reset (s14-public-native-high (s14-native-cold powerup) 0 1))
       (rx (cadr pins)))
    (implies (and (bitp rx)
                  (equal pins (list (car pins) rx))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (s14-v2-prefix-retains-known-b-p powerup prefix)
                  (s14-scalar-literal-clock-history-inputs-p :b past 1 rom
                    after-reset nil (acl2::tp-reset)))
      (s14-v2-prefix-retains-known-b-p powerup (s14-v2-prefix-clock bank pins rom prefix))))
  :hints (("Goal"
    :use ((:instance s14-the-scalar-and-retained-b-prefixes-reach-the-same-physical-state
             (past (caddr (cddddr (cddddr prefix)))) (edge 1)
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil))
          (:instance s14-fitted-scalar-prefix-carries-the-original-state-of-the-same-pin-history
             (history (caddr (cddddr (cddddr prefix)))) (edge 1)
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil) (shadow nil) (dirty nil))
          (:instance s14-scalar-literal-prefix-agrees-from-any-modeled-powerup
             (bank :b) (history (caddr (cddddr (cddddr prefix))))
             (tape (acl2::tp-get :tape (car (cddddr prefix)))))
          (:instance s14-v2-running-pins-retain-the-known-literal-b-history
             (scalar-marks
               (cadddr (s14-fitted-scalar-service-prefix
                         (caddr (cddddr (cddddr prefix))) 1 rom
                         (s14-public-native-high (s14-native-cold powerup) 0 1)
                         nil (acl2::tp-reset) nil)))))
    :expand ((s14-B-history-actual-state (s14-native-cold powerup)
               (cons '(0 1) (caddr (cddddr (cddddr prefix))))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-v2-prefix-retains-known-b-p
          (:e assoc-equal) (:e natp) (:e endp) (:e equal) (:e bitp)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
