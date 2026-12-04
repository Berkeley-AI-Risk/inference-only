; Dispatch the reached data providers at the actual age-zero or age-one clock.
(in-package "SV")

(include-book "native-fetch-reached-storage-words" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-scratch-banks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-reached-cache-tape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-dependent-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(include-book "native-fetch-scalar-banks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-reached-fetch-bank-clock-inputs-p (bank history powerup rx)
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)) (marks (cadddr old))
       (view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref)))
       (pre (s14-public-native-pre prior 1 rx))
       (base (s14-public-native-base 1 rx prior))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
       (positions (s14-fetch-history-positions-at-clock prior ref))
       (ins (nth pc *s14-pc-insns*))
       (arg (car (s14-fetch-operands-of-bank bank (cddr ins)))))
    (implies (member-equal bank (s14-operand-fetch-banks-at-age pc age))
      (case bank
        (:tape
         (and (equal pc 0) (equal age 0)
              (m5d-tap-read-typed prior rx) (m5d-vg-healthy-contacts prior rx)
              (m5d-vg-uncancelled prior rx)
              (natp (nth 8 view)) (< (nth 8 view) (len tape)) (natp (nth (nth 8 view) tape))))
        ((:kc :vc)
         (and (equal age 0) (equal pc (if (eq bank :kc) 43 51))
              (m5d-rkv-healthy-clock prior rx) (s14-kv-depth-bits-known prior)))
        (:exp (and (equal age 1) (or (equal pc 48) (equal pc 76))
                   (s14-live-original-exp-operand-bits-match-p prior ref rom)))
        ((:weights :rotary)
         (let* ((number (s14-fetch-bank-at-board-cut pc age base))
                (lane (if (eq bank :weights) (s14-fetch-weight-lane number) (s14-fetch-rotary-lane)))
                (address (s14-fetch-clock-template-rom-address arg prior))
                (word (acl2::tp-read address ram rom tape)))
           (and (member-equal lane acl2::*s14-native-event-lanes*) (eq (car lane) bank)
                (s14-fetch-address-clock-selected-p bank prior rx)
                (s14-fetch-clock-rom-address-domain prior rx)
                (svex-env-boolmasks-ok base (s14-fetch-original-rom-address-masks bank))
                (equal (s14-probe-bit (nth 2 lane) pre) 1)
                (if (eq bank :weights)
                    (and (eq (s14-effect-fetch-bank-family pc age) :weights)
                         (svex-env-boolmasks-ok base (s14-fetch-weight-low-address-masks))
                         (svex-env-boolmasks-ok base (s14-fetch-weight-observation-masks number)))
                  (svex-env-boolmasks-ok base (s14-fetch-rotary-observation-masks)))
                (if (equal age 0)
                    (and (eq (car arg) :rom) (member-equal arg (cddr ins))
                         (eq (s14-read-bank arg) bank)
                         (not (member-eq (car ins) '(:embed :lut)))
                         (equal (s14-fetch-history-bank-arguments bank positions)
                                (list (list address word))))
                  (and (eq bank :weights) (equal age 1) (equal pc 1) (natp (nth 4 view))
                       (s14-fetch-clock-token-matches-the-original-read prior rx ram tape))))))
        (otherwise
         (cond ((assoc-eq bank acl2::*s14-scratch-layout*)
                (let* ((dec (acl2::s14-cold-current-decode ref))
                       (key (acl2::tp-address arg (cadr dec)))
                       (lane (s14-native-scratch-row bank)))
                  (and (consp arg) (eq (car arg) bank) (natp (s14-flat-address key))
                       (member-equal arg (cddar dec))
                       (s14-joint-service-sample-ready (list 1 rx) rom prior ref)
                       (equal (s14-probe-bit (nth 2 lane) pre) 1))))
               ((assoc-eq bank *s14-physical-scalar-registers*)
                (let ((lane (s14-scalar-native-lane bank)))
                  (and (equal arg (list bank))
                       (s14-scalar-literal-clock-history-inputs-p bank history 1 rom initial nil (acl2::tp-reset))
                       (assoc-equal (list bank) (cadr (acl2::m5d-inflight rom ref)))
                       (acl2::s14-word-defined (list bank) marks)
                       (equal (car (s14-scalar-clock-word bank prior 1 rx)) 1)
                       (equal (s14-probe-bit (nth 2 lane) pre) 1))))
               (t nil)))))))

(defun s14-reached-fetch-bank-clock-input-list-p (banks history powerup rx)
  (if (endp banks) t
    (and (s14-reached-fetch-bank-clock-inputs-p (car banks) history powerup rx)
         (s14-reached-fetch-bank-clock-input-list-p (cdr banks) history powerup rx))))

(local
 (defthmd s14-reached-fetch-selected-tape-case
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age))
                  (eq bank :tape))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :use (s14-reached-selected-tape-prefix-supplies-the-pc-zero-fetch-bank)
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
          s14-fetch-qualified-observer-phase-p s14-fetch-source-cursor-p
          (:e equal) (:e nfix) (:e natp) (:e member-equal) (:e assoc-equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-fetch-selected-kv-case
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age))
                  (member-eq bank '(:kc :vc)))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :use ((:instance s14-fetch-storage-prefix-has-the-original-service-endpoint (bank :x))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-reached-selected-cache-operand-supplies-the-fitted-fetch-bank
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank :x) (probe 0)))
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
          s14-joint-public-and-storage-alignment member-equal
          (:e equal) (:e nfix) (:e natp) (:e member-equal) (:e assoc-equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-fetch-selected-exp-case
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age))
                  (eq bank :exp))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :use (s14-reached-age-one-exp-input-uses-the-exact-old-a-bits
          (:instance s14-fetch-history-exp-qualifier-and-selected-a-supply-the-literal-row
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
          s14-fetch-qualified-observer-phase-p
          (:e equal) (:e nfix) (:e natp) (:e member-equal) (:e assoc-equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-fetch-selected-rom-case
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age))
                  (or (eq bank :weights) (eq bank :rotary)))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :cases ((equal bank :weights)
            (equal (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup)))) 0))
    :use ((:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank :x) (probe 0))
          (:instance s14-fetch-history-age-one-embedding-provider-from-fitted-rom
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-fetch-history-age-zero-immutable-provider-from-fitted-rom
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))
            (arg (car (s14-fetch-operands-of-bank bank
                   (cddr (nth (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))
                             *s14-pc-insns*)))))))
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
          s14-joint-public-and-storage-alignment
          s14-fetch-qualified-observer-phase-p s14-fetch-source-cursor-p
          (:e equal) (:e nfix) (:e natp) (:e member-equal) (:e assoc-equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-fetch-selected-ordinary-case
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age))
                  (not (member-eq bank '(:tape :kc :vc :exp :weights :rotary))))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :use ((:instance s14-all-storage-banks-observe-one-old-service-and-mark-state (left :x) (right bank))
          s14-reached-scalar-row-supplies-every-position-of-the-fitted-bank
          (:instance s14-reached-scratch-row-supplies-every-position-of-the-fitted-bank
            (arg (car (s14-fetch-operands-of-bank bank
                   (cddr (nth (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))
                             *s14-pc-insns*)))))))
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
          member-equal
          (:e equal) (:e nfix) (:e natp) (:e member-equal) (:e assoc-equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-selected-fetch-bank-has-the-original-argument-data
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :use ((:instance s14-inactive-fitted-bank-needs-no-fetch-value
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          s14-reached-fetch-selected-tape-case
          s14-reached-fetch-selected-kv-case
          s14-reached-fetch-selected-exp-case
          s14-reached-fetch-selected-rom-case
          s14-reached-fetch-selected-ordinary-case)
    :in-theory (union-theories '(member-equal (:e member-equal) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-every-selected-bank-supplies-the-literal-fetch-data
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup)) (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-reached-fetch-bank-clock-input-list-p banks history powerup rx))
      (s14-fetch-history-bank-providers-p banks (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :induct (s14-reached-fetch-bank-clock-input-list-p banks history powerup rx)
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-input-list-p s14-fetch-history-bank-providers-p
          endp car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-reached-selected-fetch-bank-has-the-original-argument-data (bank (car banks))))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-from-reset-the-reached-age-zero-and-one-fetches-supply-v2
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup)) (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (or (equal age 0) (equal age 1))
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-fetch-dispatch-inputs-p prior rx weight-arg)
                  (s14-reached-fetch-bank-clock-input-list-p *s14-fetch-history-banks* history powerup rx))
      (and (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior))
           (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank :x) (probe 0))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-only-selected-indexed-fetches-need-dispatch-inputs
            (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-aligned-original-fetch-with-a-typed-dispatch-field-qualifies-the-observer
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-reached-every-selected-bank-supplies-the-literal-fetch-data
            (banks *s14-fetch-history-banks*))
          (:instance s14-fetch-history-one-physical-fetch-supplies-v2-readiness
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-fetch-history-fitted-bank-data-p
          (:e assoc-equal) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
