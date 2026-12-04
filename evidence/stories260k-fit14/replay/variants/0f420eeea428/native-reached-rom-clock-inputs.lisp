; Compose the original running FETCH clock with the selected fitted ROM inputs.
(in-package "SV")

(include-book "native-reached-rom-clock-masks" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-reached-rotary-site-has-no-indexed-dispatch-field
   (implies (member-equal pc *s14-rotary-sites*)
     (equal (s14-effect-fetch-bank-family pc 0) nil))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal (:e s14-effect-fetch-bank-family) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-scheduled-weight-read-selects-the-weight-dispatch-field
   (implies (member-equal :weights (s14-operand-fetch-banks-at-age pc age))
     (equal (s14-effect-fetch-bank-family pc age) :weights))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-fetch-bank-family) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-rom-clock-nine-bit-token-is-an-integer
   (implies (unsigned-byte-p 9 word) (integerp word))
   :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local
 (defthmd s14-rom-address-domain-types-the-embedding-column
   (implies (s14-fetch-clock-rom-address-domain prior rx)
     (natp (nth 4 (m5d-vg-cursor-view prior))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-clock-rom-address-domain s14-in-address-domain
                  unsigned-byte-p integer-range-p natp)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-rom-old-clock-links-the-fitted-and-original-ages
   (b* ((old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref (caddr old)))
     (implies (s14-ordinary-fetch-old-clock-context-p history powerup rx)
       (equal (nth 3 (m5d-vg-cursor-view prior)) (nfix (acl2::tp-get :age ref)))))
   :hints (("Goal"
     :use (s14-reached-rom-clock-uses-the-original-running-cursor-and-permit
           (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
     :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p
           s14-joint-public-and-storage-alignment car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-selected-rom-clock-derives-its-address-and-dispatch
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref)))
       (base (s14-public-native-base 1 rx prior))
       (arg (car (s14-fetch-operands-of-bank bank (cddr (nth pc *s14-pc-insns*))))))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (or (eq bank :weights) (eq bank :rotary))
                  (member-eq bank (s14-operand-fetch-banks-at-age pc age))
                  (unsigned-byte-p 9 (s14-scalar-actual-word :token t prior)))
      (and (s14-fetch-clock-rom-address-domain prior rx)
           (s14-fetch-address-clock-selected-p bank prior rx)
           (svex-env-boolmasks-ok base (s14-fetch-original-rom-address-masks bank))
           (implies (eq bank :weights) (eq (s14-effect-fetch-bank-family pc age) :weights))
           (s14-fetch-dispatch-inputs-p prior rx arg)
           (s14-fetch-selected-field-known-p pc age base))))
  :hints (("Goal"
    :cases ((eq bank :weights))
    :use (s14-reached-rom-clock-uses-the-original-running-cursor-and-permit
          s14-rom-old-clock-links-the-fitted-and-original-ages
          (:instance s14-scheduled-weight-read-selects-the-weight-dispatch-field
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (age (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-selected-rom-clock-follows-the-original-template-and-phase
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (age (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-reached-rotary-site-has-no-indexed-dispatch-field
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-reached-rom-clock-token-latch-supplies-the-address-cone-and-ten-bits
            (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-progress-and-nine-token-bits-supply-the-fitted-rom-address-domain
            (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-reached-rom-phase-tests-the-actual-prior-pc-and-age
            (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-reached-rom-clock-supplies-the-physical-address-masks
            (number 0) (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-only-selected-indexed-fetches-need-dispatch-inputs
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (weight-arg (car (s14-fetch-operands-of-bank bank
                          (cddr (nth (nth 2 (m5d-vg-cursor-view
                                   (car (s14-fetch-storage-prefix :x history powerup)))) *s14-pc-insns*)))))))
    :in-theory (union-theories '(s14-fetch-dispatch-inputs-p s14-rom-clock-nine-bit-token-is-an-integer
          (:e equal) (:e member-equal) (:e car) (:e natp) (:e <) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-selected-rom-derives-the-bank-clock-inputs
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (or (eq bank :weights) (eq bank :rotary))
                  (member-eq bank (s14-operand-fetch-banks-at-age pc age))
                  (unsigned-byte-p 9 (s14-scalar-actual-word :token t prior))
                  (implies (equal age 1) (s14-fetch-clock-token-matches-the-original-read prior rx
                      (acl2::tp-get :ram ref) (acl2::tp-get :tape ref))))
      (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)))
  :hints (("Goal"
    :use (s14-reached-rom-clock-uses-the-original-running-cursor-and-permit
          s14-rom-old-clock-links-the-fitted-and-original-ages
          s14-reached-selected-rom-clock-derives-its-address-and-dispatch
          (:instance s14-selected-rom-clock-follows-the-original-template-and-phase
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (age (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-selected-rom-clock-enables-its-real-sampled-lane
            (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-reached-rom-clock-supplies-the-physical-address-masks
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (number (s14-fetch-bank-at-board-cut
                      (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))
                      (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup))))
                      (s14-public-native-base 1 rx (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-reached-age-zero-rom-position-is-the-single-original-argument
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
          s14-rom-address-domain-types-the-embedding-column s14-rom-clock-nine-bit-token-is-an-integer
          (:e equal) (:e member-equal) (:e assoc-equal) (:e <)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-rom-clock-supplies-the-original-selected-bank-provider
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (or (eq bank :weights) (eq bank :rotary))
                  (member-eq bank (s14-operand-fetch-banks-at-age pc age))
                  (unsigned-byte-p 9 (s14-scalar-actual-word :token t prior))
                  (implies (equal age 1) (s14-fetch-clock-token-matches-the-original-read prior rx
                      (acl2::tp-get :ram ref) (acl2::tp-get :tape ref))))
      (and (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)
           (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
             (s14-fetch-observer-table-rows pc age prior rx)))))
  :hints (("Goal"
    :use (s14-reached-rom-clock-uses-the-original-running-cursor-and-permit
          s14-reached-selected-rom-clock-derives-its-address-and-dispatch
          s14-reached-selected-rom-derives-the-bank-clock-inputs
          s14-reached-selected-fetch-bank-has-the-original-argument-data
          (:instance s14-aligned-original-fetch-with-a-typed-dispatch-field-qualifies-the-observer
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-age-zero-weights-and-rotary-supply-the-selected-fetch-inputs
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (or (eq bank :weights) (eq bank :rotary))
                  (equal (nfix (acl2::tp-get :age ref)) 0)
                  (member-eq bank (s14-operand-fetch-banks-at-age pc 0))
                  (unsigned-byte-p 9 (s14-scalar-actual-word :token t prior)))
      (and (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)
           (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
             (s14-fetch-observer-table-rows pc 0 prior rx)))))
  :hints (("Goal"
    :use s14-reached-rom-clock-supplies-the-original-selected-bank-provider
    :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-embedding-age-one-supplies-the-selected-weight-fetch-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x prefix powerup))
       (history (append prefix (list (list 1 token-rx))))
       (new (s14-fetch-storage-prefix :x history powerup))
       (prior (car new)) (ref (caddr new)))
    (implies (and (s14-ordinary-fetch-old-clock-context-p prefix powerup token-rx)
                  (equal (nth 2 (m5d-vg-cursor-view (car old))) 1)
                  (equal (nfix (acl2::tp-get :age (caddr old))) 0)
                  (s14-scalar-literal-clock-history-inputs-p :token prefix 1 rom initial nil (acl2::tp-reset))
                  (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (equal (nth 2 (m5d-vg-cursor-view prior)) 1)
                  (equal (nfix (acl2::tp-get :age ref)) 1))
      (and (s14-fetch-clock-token-matches-the-original-read prior rx
             (acl2::tp-get :ram ref) (acl2::tp-get :tape ref))
           (s14-reached-fetch-bank-clock-inputs-p :weights history powerup rx)
           (s14-fetch-history-bank-provider-p :weights (s14-fetch-history-positions-at-clock prior ref)
             (s14-fetch-observer-table-rows 1 1 prior rx)))))
  :hints (("Goal"
    :use ((:instance s14-reached-pc1-prefetch-installs-the-exact-nine-bit-embedding-token
            (history prefix) (rx token-rx) (next-rx rx))
          (:instance s14-reached-rom-clock-supplies-the-original-selected-bank-provider
            (bank :weights) (history (append prefix (list (list 1 token-rx))))))
    :in-theory (union-theories '((:e s14-operand-fetch-banks-at-age) (:e member-equal) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-rotary-address-and-observation-masks-use-the-original-status
   (let ((base (s14-public-native-base 1 rx prior)))
     (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                   (s14-native-non-exp-cursor-status-state-known prior))
       (and (svex-env-boolmasks-ok base (s14-fetch-original-rom-address-masks :rotary))
            (svex-env-boolmasks-ok base (s14-fetch-rotary-observation-masks)))))
   :hints (("Goal"
     :use ((:instance s14-non-exp-cursor-mask-follows-from-fitted-prior-state (rst 1))
           (:instance s14-exp-covered-mask-rows-supply-a-known-environment
             (needed (s14-fetch-original-rom-address-masks :rotary))
             (supplied *s14-native-cursor-non-exp-mask*)
             (env (s14-public-native-base 1 rx prior)))
           (:instance s14-exp-covered-mask-rows-supply-a-known-environment
             (needed (s14-fetch-rotary-observation-masks))
             (supplied *s14-native-cursor-non-exp-mask*)
             (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known
           (:e s14-exp-mask-rows-covered-p) (:e svar-boolmasks-p) (:e bitp)
           (:e s14-fetch-original-rom-address-masks) (:e s14-fetch-rotary-observation-masks))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-rotary-clock-supplies-its-physical-lane-and-masks
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (base (s14-public-native-base 1 rx prior))
       (lane (s14-fetch-rotary-lane)))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (equal (nfix (acl2::tp-get :age ref)) 0)
                  (member-eq :rotary (s14-operand-fetch-banks-at-age pc 0)))
      (and (member-equal lane acl2::*s14-native-event-lanes*)
           (eq (car lane) :rotary)
           (equal (s14-probe-bit (nth 2 lane) (s14-public-native-pre prior 1 rx)) 1)
           (s14-fetch-address-clock-selected-p :rotary prior rx)
           (svex-env-boolmasks-ok base (s14-fetch-original-rom-address-masks :rotary))
           (svex-env-boolmasks-ok base (s14-fetch-rotary-observation-masks)))))
  :hints (("Goal"
    :use (s14-reached-rom-clock-uses-the-original-running-cursor-and-permit
          s14-rom-old-clock-links-the-fitted-and-original-ages
          (:instance s14-selected-rom-clock-follows-the-original-template-and-phase
            (bank :rotary) (age 0)
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-reached-rotary-site-has-no-indexed-dispatch-field
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-selected-rom-clock-enables-its-real-sampled-lane
            (bank :rotary) (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-reached-rom-phase-tests-the-actual-prior-pc-and-age
            (bank :rotary) (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-rotary-address-and-observation-masks-use-the-original-status
            (prior (car (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-fetch-selected-field-known-p (:e member-equal) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
