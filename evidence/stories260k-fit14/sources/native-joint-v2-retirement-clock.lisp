; Classify the actual running STORE-age sample and discharge its payload.
(in-package "SV")

(include-book "native-joint-v2-prefix-state" :dir :fit14-running-b-foundation
              :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-store-clock" :dir :fit14-retirement-phase-store :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-terminal-best-width" :dir :fit14-retirement-phase-best :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fitted-terminal-max-entry-is-an-original-completion
   (implies (s14-m1-terminal-max-entry ref)
            (s14-m1-active-completion-p ref rom))
   :hints (("Goal"
     :in-theory (union-theories '(s14-m1-terminal-max-entry s14-m1-active-completion-p
           s14-m1-slot-final-p s14-m1-effective-txn (:e acl2::tp-slot) (:e member-equal)
           (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-completion-agrees-with-the-actual-terminal-coordinates
   (let ((pins (list 1 rx)))
     (implies (and (bitp rx)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (s14-native-non-exp-cursor-status-state-known prior)
                   (equal (acl2::m5ds-phase pins ref) :run))
       (iff (s14-m1-active-completion-p ref rom)
            (s14-event-cursor-can-complete (m5d-vg-cursor-view prior)))))
   :hints (("Goal"
     :use ((:instance s14-running-original-completion-chooses-the-fitted-terminal-clock
             (pins (list 1 rx)))
           s14-aligned-terminal-service-clock-retires-the-original-max-entry
           s14-fitted-terminal-max-entry-is-an-original-completion)
     :in-theory (union-theories '(s14-aligned-terminal-service-clockp
           s14-joint-public-and-storage-alignment (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-retirement-age-uses-the-old-known-arithmetic-words
   (b* ((pins (list 1 rx))
        (age (nfix (acl2::tp-get :age ref))))
     (implies (and (bitp rx)
                   (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                   (s14-joined-arithmetic-state-p prior ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (or (equal age 7) (equal age 127)))
       (and (m5d-vg-healthy-contacts prior rx)
            (s14-native-non-exp-cursor-status-state-known prior)
            (m5d-vg-known-words (s14-public-native-base 1 rx prior)))))
   :hints (("Goal"
     :use ((:instance s14-joined-original-running-clock-supplies-the-checked-engine-health
             (pins (list 1 rx)))
           (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (pins (list 1 rx)))
           s14-full-arithmetic-cursor-status-supplies-old-non-exp-status
           s14-real-released-clock-supplies-nonraw-and-complete-arithmetic-status
           (:instance s14-a-live-divider-request-is-at-the-original-age-two-cursor (rst 1))
           (:instance s14-an-actual-exp-request-can-only-sample-a-released-unparked-age-one-clock
             (rst 1)))
     :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
           s14-joint-public-and-storage-alignment s14-joined-arithmetic-state-p
           s14-iterative-registers-known s14-divider-request-denominator-positive
           (:e bitp) (:e equal) (:e nfix) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-running-reserved-age-without-a-write-selects-the-fitted-offslot
   (b* ((pins (list 1 rx))
        (age (nfix (acl2::tp-get :age ref)))
        (view (m5d-vg-cursor-view prior)))
     (implies (and (bitp rx)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (or (equal age 7) (equal age 127))
                   (not (s14-scratch-original-write-clock rom ref)))
       (s14-offslot-cursor-p (nth 2 view) view)))
   :hints (("Goal"
     :use ((:instance s14-aligned-nonfetch-nonwrite-clock-is-interior-or-offslot (pins (list 1 rx)))
           (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (pins (list 1 rx)))
           (:instance s14-aligned-original-running-clock-has-fitted-busy-and-age (pins (list 1 rx))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
           s14-effect-between-port-clocks s14-effect-between-memory-ages
           member-equal (:e member-equal) (:e endp) (:e equal) (:e nfix) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-actual-running-retirement-clock-supplies-the-store-or-terminal-payload
  (b* (((list prior ghost & & ref & & & & & &) prefix)
       (rom (acl2::stories260k-fixed-rom))
       (pins (list 1 rx))
       (age (nfix (acl2::tp-get :age ref)))
       (view (m5d-vg-cursor-view prior))
       (pre (s14-public-native-pre prior 1 rx))
       (writep (s14-scratch-original-write-clock rom ref))
       (complete (s14-m1-active-completion-p ref rom)))
    (implies (and (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (bitp rx) (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal age 7) (equal age 127))
                  (implies writep
                    (equal (s14-native-store-result-projection 64 pre)
                           (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
      (and (iff complete (s14-event-cursor-can-complete view))
           (cond (complete
                  (and (equal (s14-retire-best-write-value pre) (s14-m1-final-best ref))
                       (s14-effect-history-retire-ready prior rx rom ref)))
                 (writep (s14-effect-history-store-ready prior rx ref))
                 (t (s14-offslot-cursor-p (nth 2 view) view)))
           (s14-aligned-v2-phase-payloads-p pins prior ghost rom ref))))
  :hints (("Goal"
    :use ((:instance s14-retirement-age-uses-the-old-known-arithmetic-words
            (prior (car prefix)) (phase (cadddr prefix))
            (ref (car (cddddr prefix))) (marks (cadr (cddddr prefix)))
            (defined (caddr (cddddr prefix))) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-original-completion-agrees-with-the-actual-terminal-coordinates
            (prior (car prefix)) (phase (cadddr prefix))
            (ref (car (cddddr prefix))) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-running-original-completion-chooses-the-fitted-terminal-clock
            (prior (car prefix)) (phase (cadddr prefix))
            (ref (car (cddddr prefix))) (pins (list 1 rx)) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-reached-terminal-result-bus-supplies-the-exact-signed-best-sample
            (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
            (rom (acl2::stories260k-fixed-rom)) (start 1) (history (caddr (cddddr (cddddr prefix)))))
          (:instance s14-terminal-window-and-signed-best-provide-the-real-v2-retirement-sample
            (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
            (rom (acl2::stories260k-fixed-rom)) (witness (cadr (cddddr (cddddr prefix)))))
          (:instance s14-v2-the-original-final-slot-is-the-literal-write-clock
            (ref (car (cddddr prefix))) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-v2-retained-result-and-healthy-cursor-supply-the-normal-store-record
            (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
            (start-edge 1) (history (caddr (cddddr (cddddr prefix)))))
          (:instance s14-running-reserved-age-without-a-write-selects-the-fitted-offslot
            (prior (car prefix)) (phase (cadddr prefix))
            (ref (car (cddddr prefix))) (rom (acl2::stories260k-fixed-rom))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p s14-m1-active-completion-p s14-m1-final-best
          s14-aligned-v2-phase-payloads-p (:e equal) (:e member-equal)
          (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
