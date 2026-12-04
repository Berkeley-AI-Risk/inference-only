; Supply the retained special row checks from the actual reached FETCH clocks.
(in-package "SV")

(include-book "native-joint-issue-exceptions" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-join" :dir :fit14-issue-special
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-reached-special-clock-inputs" :dir :fit14-reached-special-inputs
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-issue-tape-capture-checks-the-reached-ordered-row
   (b* ((old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref (caddr old))
        (rom (acl2::stories260k-fixed-rom))
        (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
     (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 0 i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                   (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                   (s14-reached-fetch-bank-clock-inputs-p :tape history powerup rx0))
       (s14-issue-special-row-check-p :tape 0 prior rx0 rx1 rx2)))
   :hints (("Goal"
     :use (s14-reached-pc-zero-tape-prefix-supplies-the-original-held-role
           s14-the-admitted-tape-entry-at-the-reached-fetch-is-a-nine-bit-token
           (:instance s14-qualified-fetch-phase-reads-the-original-age
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup))) (rx rx0))
           (:instance s14-a-certified-special-capture-checks-the-selected-fitted-row
             (bank :tape) (pc 0) (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (argument (list (list :tape pos)
                         (nth pos (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup))))))))
     :in-theory (union-theories '(s14-intake-prefix-p s14-reached-fetch-bank-clock-inputs-p
           nth (:e s14-operand-fetch-banks-at-age) (:e equal) (:e nfix) (:e natp)
           (:e member-equal) (:e zp) (:e binary-+) (:e s14-role-name) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-legal-intake-and-qualified-fetches-type-both-kv-read-clocks
   (let ((middle (s14-public-native-high prior 1 rx0)))
     (implies (and (booleanp v)
                   (s14-intake-prefix-p prior rx0 rx1 rx2 (s14-intake-kv-pc v) i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                   (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                   (s14-kv-depth-bits-known prior))
       (s14-intake-kv-clock-p v prior rx0 rx1 rx2)))
   :hints (("Goal"
     :use ((:instance s14-legal-public-sampled-edge-preserves-kv-depth-bits (rst 1) (rx rx0))
           (:instance s14-checked-cursor-masks-supply-the-shared-kv-running-premise (rx rx0))
           (:instance s14-checked-cursor-masks-supply-the-shared-kv-running-premise
             (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
           (:instance s14-public-state-and-kv-depth-bits-type-the-actual-fitted-read
             (bank (m5d-rkv-bank ell)) (rx rx0))
           (:instance s14-public-state-and-kv-depth-bits-type-the-actual-fitted-read
             (bank (m5d-rkv-bank ell)) (prior (s14-public-native-high prior 1 rx0)) (rx rx1)))
     :in-theory (union-theories '(s14-intake-kv-clock-p s14-intake-prefix-p
           s14-reached-arithmetic-interval-p s14-fetch-qualified-observer-phase-p
           m5d-rkv-bank nth (:e bitp) (:e endp) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-issue-kv-capture-checks-the-reached-ordered-row
   (b* ((old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref0 (caddr old))
        (middle (s14-public-native-high prior 1 rx0))
        (rom (acl2::stories260k-fixed-rom))
        (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
     (implies (and (booleanp v)
                   (s14-intake-prefix-p prior rx0 rx1 rx2 (s14-intake-kv-pc v) i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                   (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                   (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                   (equal (acl2::m5ds-phase (list 1 rx0) ref0) :run))
       (s14-issue-special-row-check-p (s14-intake-kv-role v) (s14-intake-kv-pc v)
                                      prior rx0 rx1 rx2)))
   :hints (("Goal"
     :use (s14-reached-special-fetch-prefix-knows-kv-depth-and-the-exclusive-owner
           (:instance s14-legal-intake-and-qualified-fetches-type-both-kv-read-clocks
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (ref0 (caddr (s14-fetch-storage-prefix :x history powerup))))
           s14-reached-kv-fetch-clock-qualifies-the-original-capture-and-hold
           (:instance s14-original-kv-row-supplies-intake-and-the-held-issue-lane
             (prior (car (s14-fetch-storage-prefix :x history powerup))))
           (:instance s14-a-certified-special-capture-checks-the-selected-fitted-row
             (bank (s14-intake-kv-role v)) (pc (s14-intake-kv-pc v))
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (argument (s14-intake-kv-original-argument history 1 (acl2::stories260k-fixed-rom)))))
     :in-theory (union-theories '(s14-role-name s14-intake-kv-role (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-issue-exp-capture-checks-the-reached-ordered-row
   (b* ((old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref0 (caddr old))
        (extended (append history (list (list 1 rx0))))
        (new (s14-fetch-storage-prefix :x extended powerup))
        (middle (car new)) (ref1 (caddr new))
        (rom (acl2::stories260k-fixed-rom))
        (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
     (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                   (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                   (member-equal :exp (s14-operand-fetch-banks-at-age pc 1))
                   (s14-reached-fetch-bank-clock-inputs-p :exp extended powerup rx1)
                   (s14-scratch-service-history-inputs extended 1 rom initial (acl2::tp-reset))
                   (equal (acl2::m5ds-phase (list 1 rx1) ref1) :run))
       (s14-issue-special-row-check-p :exp pc prior rx0 rx1 rx2)))
   :hints (("Goal"
     :use ((:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
             (bank :x) (pins (list 1 rx0)))
           (:instance s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (ref0 (caddr (s14-fetch-storage-prefix :x history powerup)))
             (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))))
           s14-reached-exp-old-a-supplies-the-original-age-one-held-role
           (:instance s14-a-certified-special-capture-checks-the-selected-fitted-row
             (bank :exp) (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (argument (s14-fetch-exp-reference-argument
                         (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))))))
     :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p (:e s14-role-name) (:e equal) (:e member-equal)
           car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-issue-rom-captures-check-the-reached-ordered-rows
   (b* ((old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref0 (caddr old))
        (extended (append history (list (list 1 rx0))))
        (new (s14-fetch-storage-prefix :x extended powerup))
        (middle (car new)) (ref1 (caddr new)))
     (implies (and (natp pc) (< pc 104)
                   (or (eq bank :weights) (eq bank :rotary))
                   (or (member-equal bank (s14-operand-fetch-banks-at-age pc 0))
                       (member-equal bank (s14-operand-fetch-banks-at-age pc 1)))
                   (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                   (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                   (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx0)
                   (s14-reached-fetch-bank-clock-inputs-p bank extended powerup rx1))
       (s14-issue-special-row-check-p bank pc prior rx0 rx1 rx2)))
   :hints (("Goal"
     :cases ((member-equal bank (s14-operand-fetch-banks-at-age pc 0)))
     :use ((:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
             (bank :x) (pins (list 1 rx0)))
           s14-the-original-rom-fetch-mask-uses-age-one-only-for-embedding-weights
           (:instance s14-reached-original-age-zero-weight-or-rotary-operand-reaches-physical-issue
             (role bank)
             (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))
             (edge (1+ (len history))))
           s14-reached-embedding-token-address-and-weight-reach-physical-issue
           (:instance s14-a-certified-special-capture-checks-the-selected-fitted-row
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (argument
              (let* ((old (s14-fetch-storage-prefix :x history powerup))
                     (ref (caddr old))
                     (arg (car (s14-fetch-operands-of-bank bank (cddr (nth pc *s14-pc-insns*)))))
                     (address (s14-fetch-clock-template-rom-address arg (car old))))
                (list address (acl2::tp-read address (acl2::tp-get :ram ref)
                                (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref))))))
           (:instance s14-a-certified-special-capture-checks-the-selected-fitted-row
             (bank :weights) (pc 1) (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (argument
              (let* ((old (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))
                     (ref (caddr old)) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
                     (address (s14-fetch-clock-embedding-rom-address (car old) ram tape)))
                (list address (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape))))))
     :in-theory (union-theories '(acl2::m5ds-next mv-nth (:e mv-nth) (:e equal) (:e natp) (:e s14-role-name)
           car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-selected-reached-special-captures-supply-the-scheduled-issue-rows
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref0 (caddr old))
       (extended (append history (list (list 1 rx0))))
       (new (s14-fetch-storage-prefix :x extended powerup))
       (middle (car new)) (ref1 (caddr new))
       (rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (schedule (append (s14-operand-fetch-banks-at-age pc 0)
                         (s14-operand-fetch-banks-at-age pc 1))))
    (implies (and (natp pc) (< pc 104)
                  (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (s14-scratch-service-history-inputs extended 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase (list 1 rx0) ref0) :run)
                  (equal (acl2::m5ds-phase (list 1 rx1) ref1) :run)
                  (s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :exp) history powerup rx0)
                  (s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :exp) extended powerup rx1)
                  (subsetp-equal banks (cons :immediate schedule)))
      (s14-issue-scheduled-special-rows-p banks pc prior rx0 rx1 rx2)))
  :hints (("Goal" :induct (len banks)
    :in-theory (union-theories '(s14-issue-scheduled-special-rows-p s14-special-fetch-role-p
          s14-reached-fetch-bank-clock-input-list-p subsetp-equal member-equal acl2::member-of-append
          s14-intake-kv-role s14-intake-kv-pc (:e booleanp) len endp (:e endp) (:e equal) (:e natp)
          (:e member-equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/1"
    :cases ((eq (car banks) :tape) (eq (car banks) :kc) (eq (car banks) :vc)
            (eq (car banks) :exp) (or (eq (car banks) :weights) (eq (car banks) :rotary)))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1.5"
    :use (s14-issue-tape-capture-checks-the-reached-ordered-row
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age (age 0))
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age (age 1))))
   ("Subgoal *1/1.4"
    :use ((:instance s14-issue-kv-capture-checks-the-reached-ordered-row
            (v nil) (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))))
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age (age 0))
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age (age 1))
          (:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
            (bank :x) (pins (list 1 rx0)))))
   ("Subgoal *1/1.3"
    :use ((:instance s14-issue-kv-capture-checks-the-reached-ordered-row
            (v t) (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))))
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age (age 0))
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age (age 1))
          (:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
            (bank :x) (pins (list 1 rx0)))))
   ("Subgoal *1/1.2"
    :use (s14-issue-exp-capture-checks-the-reached-ordered-row
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age (age 0))
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age (age 1))))
   ("Subgoal *1/1.1"
    :use ((:instance s14-issue-rom-captures-check-the-reached-ordered-rows (bank (car banks)))))))
