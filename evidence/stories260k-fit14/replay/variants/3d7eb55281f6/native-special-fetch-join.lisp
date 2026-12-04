; Join the exact fitted special bank contact to the original FETCH operand.
(in-package "SV")

(include-book "native-special-fetch-v2" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-rom-samples" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(local
 (defun s14-special-rom-fetch-mask-at-pc-p (pc)
   (let ((first (s14-operand-fetch-banks-at-age pc 0))
         (second (s14-operand-fetch-banks-at-age pc 1)))
     (and (not (member-eq :rotary second))
          (if (equal pc 1)
              (and (member-eq :weights second) (not (member-eq :weights first)))
            (not (member-eq :weights second)))))))

(local
 (defun s14-special-rom-fetch-mask-prefix-p (count)
   (if (zp count)
       t
     (and (s14-special-rom-fetch-mask-at-pc-p (1- count))
          (s14-special-rom-fetch-mask-prefix-p (1- count))))))

(local
 (defthmd s14-special-rom-fetch-mask-prefix-covers-the-selected-pc
   (implies (and (natp count) (natp pc) (< pc count)
                 (s14-special-rom-fetch-mask-prefix-p count))
     (s14-special-rom-fetch-mask-at-pc-p pc))
   :hints (("Goal"
     :induct (s14-special-rom-fetch-mask-prefix-p count)
     :in-theory (e/d (s14-special-rom-fetch-mask-prefix-p natp)
                     (s14-special-rom-fetch-mask-at-pc-p)))
    ("Subgoal *1/2" :cases ((equal pc (1- count)))))))

(defthmd s14-the-original-rom-fetch-mask-uses-age-one-only-for-embedding-weights
  (implies (and (natp pc) (< pc 104))
    (and (not (member-eq :rotary (s14-operand-fetch-banks-at-age pc 1)))
         (iff (member-eq :weights (s14-operand-fetch-banks-at-age pc 1)) (equal pc 1))
         (implies (equal pc 1) (not (member-eq :weights (s14-operand-fetch-banks-at-age pc 0))))))
  :hints (("Goal"
    :use ((:instance s14-special-rom-fetch-mask-prefix-covers-the-selected-pc (count 104)))
    :in-theory (union-theories '(s14-special-rom-fetch-mask-at-pc-p
          (:e s14-special-rom-fetch-mask-prefix-p) (:e equal) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-special-selected-weight-bank-is-in-the-sixteen-fitted-banks
   (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
          (age (nfix (acl2::tp-get :age ref)))
          (env (s14-public-native-base 1 rx prior)))
     (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                   (eq (s14-effect-fetch-bank-family pc age) :weights))
       (s14-special-rom-bank-p :weights (s14-fetch-bank-at-board-cut pc age env))))
   :hints (("Goal"
     :use ((:instance s14-fetch-selected-physical-bank-is-the-upper-four-weight-address-bits-or-the-exp-endpoint
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
             (env (s14-public-native-base 1 rx prior)))
           (:instance bitops::unsigned-byte-p-of-loghead (bitops::size 4) (bitops::size1 4)
             (bitops::i (logtail 14 (nth 19 (s14-snapshot-board-fields
                                             (s14-public-native-base 1 rx prior)))))))
     :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
           s14-fetch-selected-field-known-p s14-special-rom-bank-p
           unsigned-byte-p integer-range-p natp (:e nfix) (:e expt) (:e <) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-special-qualified-fetch-types-its-sample-and-pc
   (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
     (and (bitp rx) (natp (nth 2 (m5d-vg-cursor-view prior)))
          (< (nth 2 (m5d-vg-cursor-view prior)) 104)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-original-age-zero-weight-or-rotary-operand-reaches-physical-issue
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref0 (caddr old))
       (middle (s14-public-native-high prior 1 rx0))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::tp-get :ram ref0)) (tape (acl2::tp-get :tape ref0))
       (arg (car (s14-fetch-operands-of-bank role (cddr (nth pc *s14-pc-insns*)))))
       (address (s14-fetch-clock-template-rom-address arg prior))
       (value (acl2::tp-read address ram rom tape)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (equal ref1 (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge rom ref0)))
                  (or (eq role :weights) (eq role :rotary))
                  (member-equal role (s14-operand-fetch-banks-at-age pc 0))
                  (s14-reached-fetch-bank-clock-inputs-p role history powerup rx0))
      (s14-special-sampled-role-checks-p role (list address value) pc prior rx0 rx1 rx2)))
  :hints (("Goal"
    :cases ((eq role :weights))
    :use (s14-the-original-rom-fetch-mask-uses-age-one-only-for-embedding-weights
          (:instance s14-special-qualified-fetch-types-its-sample-and-pc
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))) (rx rx0))
          (:instance s14-qualified-fetch-phase-reads-the-original-age
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))) (rx rx0))
          (:instance s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-special-selected-weight-bank-is-in-the-sixteen-fitted-banks
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))) (rx rx0))
          (:instance s14-fit14-weight-row-matches-the-original-age-zero-operand
            (prior (car (s14-fetch-storage-prefix :x history powerup))) (rx rx0)
            (arg (car (s14-fetch-operands-of-bank role (cddr (nth pc *s14-pc-insns*)))))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup)))))
          (:instance s14-fit14-rotary-row-matches-the-original-age-zero-operand
            (prior (car (s14-fetch-storage-prefix :x history powerup))) (rx rx0)
            (arg (car (s14-fetch-operands-of-bank role (cddr (nth pc *s14-pc-insns*)))))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup)))))
          (:instance s14-original-age-zero-rom-sample-and-later-mask-supply-the-two-role-checks
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup)))
            (bank (if (eq role :weights)
                      (s14-fetch-bank-at-board-cut pc 0 (s14-public-native-base
                        1 rx0 (car (s14-fetch-storage-prefix :x history powerup)))) 0))))
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p s14-special-rom-lane
          s14-qualified-fetch-phase-reads-the-original-age
          (:type-prescription acl2::m5d-original-tp-read-is-integer)
          (:e s14-special-rom-bank-p) (:e natp) (:e equal) (:e nfix)
          (:e member-equal) (:e assoc-equal) (:e <) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-embedding-token-address-and-weight-reach-physical-issue
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref0 (caddr old))
       (extended (append history (list (list 1 rx0))))
       (old1 (s14-fetch-storage-prefix :x extended powerup))
       (middle (car old1)) (ref1 (caddr old1))
       (ram (acl2::tp-get :ram ref1)) (tape (acl2::tp-get :tape ref1))
       (address (s14-fetch-clock-embedding-rom-address middle ram tape))
       (value (acl2::tp-read address ram rom tape)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 1 i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-reached-fetch-bank-clock-inputs-p :weights extended powerup rx1))
      (s14-special-sampled-role-checks-p :weights (list address value) 1 prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use ((:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
            (bank :x) (pins (list 1 rx0)))
          (:instance s14-special-qualified-fetch-types-its-sample-and-pc
            (prior (car (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))) (rx rx1))
          (:instance s14-qualified-fetch-phase-reads-the-original-age
            (prior (car (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))) (rx rx1))
          (:instance s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages
            (pc 1) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup)))
            (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))))
          (:instance s14-special-selected-weight-bank-is-in-the-sixteen-fitted-banks
            (prior (car (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))) (rx rx1))
          (:instance s14-fit14-weight-row-matches-the-original-age-one-embedding-operand
            (prior (car (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))
            (rx rx1)
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x
                   (append history (list (list 1 rx0))) powerup))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x
                    (append history (list (list 1 rx0))) powerup)))))
          (:instance s14-original-age-one-weight-sample-supplies-the-embedding-role-checks
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup)))
            (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))
            (bank (s14-fetch-bank-at-board-cut 1 1 (s14-public-native-base 1 rx1
                    (car (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))))))
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p s14-special-rom-lane
          s14-qualified-fetch-phase-reads-the-original-age
          (:type-prescription acl2::m5d-original-tp-read-is-integer)
          (:e s14-operand-fetch-banks-at-age) (:e nth) (:e natp) (:e <)
          (:e equal) (:e nfix) (:e member-equal) (:e assoc-equal) (:e car) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
