; The operand cases consume the actual ordered rows from the two fitted FETCH samples.
(in-package "SV")

(include-book "native-special-fetch-role" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-phases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-kv" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-tape" :dir :fit14-special-fitted
              :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-exp" :dir :fit14-special-fitted
              :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(defund s14-special-sampled-role-checks-p (bank argument pc prior rx0 rx1 rx2)
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (reads0 (s14-intake-ordered-rows pc prior rx0))
       (reads1 (s14-intake-ordered-rows pc middle rx1))
       (issue (s14-intake-age-two-state prior rx0 rx1)))
    (and (s14-intake-argument-p bank argument reads0 reads1 prior rx0 rx1 rx2)
         (s14-fetch-history-intake-contacts-p (list bank) (list argument) reads0 prior rx0 rx1 rx2)
         (s14-short-issue-held-source-p bank (s14-intake-history-addresses pc prior rx0 rx1)
           (s14-public-native-pre issue 1 rx2)
           (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))))

(local
 (defthmd s14-special-intake-origin-view-has-the-original-pc-and-age
   (implies (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
     (and (equal (m5d-vg-cursor-view prior) (list 1 0 pc 0 i j k ell pos limit))
          (equal (nth 2 (m5d-vg-cursor-view prior)) pc)
          (equal (nth 3 (m5d-vg-cursor-view prior)) 0)
          (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit))
          (m5d-vg-healthy-contacts prior rx0)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-intake-prefix-p nth (:e zp) (:e binary-+)
           car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-pc-zero-original-tape-row-supplies-intake-and-the-held-issue-lane
  (b* ((tape (acl2::tp-get :tape ref))
       (argument (list (list :tape pos) (nth pos tape))))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 0 i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                  (m5d-tap-read-typed prior rx0) (m5d-tap-valid-prefix tape prior)
                  (natp pos) (< pos (len tape)) (unsigned-byte-p 9 (nth pos tape)))
      (s14-special-sampled-role-checks-p :tape argument 0 prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use ((:instance s14-special-intake-origin-view-has-the-original-pc-and-age (pc 0))
          (:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view (pc 0))
          (:instance s14-fit14-pc0-observer-carries-the-literal-original-copy-argument
            (rx rx0) (tape (acl2::tp-get :tape ref)) (ram (acl2::tp-get :ram ref))
            (rom (acl2::stories260k-fixed-rom)))
          (:instance acl2::m5d-literal-pc-zero-is-the-m1-tape-to-token-copy
            (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos)
            (acl2::tape (acl2::tp-get :tape ref)) (acl2::ram (acl2::tp-get :ram ref))
            (acl2::rom (acl2::stories260k-fixed-rom)))
          (:instance s14-qualified-fetch-saves-the-exact-active-lane-index-and-data
            (lane-index 46) (rx rx0))
          (:instance s14-pc-zero-selected-tape-fetch-captures-and-holds-the-original-copy-value
            (tape (acl2::tp-get :tape ref)))
          (:instance s14-tape-held-issue-observer-and-intake-read-the-same-nine-bit-cell
            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
          (:instance s14-special-source-and-retained-row-supply-the-two-operand-consumers
            (bank :tape) (lane-index 46) (address (list :tape pos))
            (value (nth pos (acl2::tp-get :tape ref)))
            (reads0 (s14-intake-ordered-rows 0 prior rx0))
            (reads1 (s14-intake-ordered-rows 0 (s14-public-native-high prior 1 rx0) rx1))))
    :in-theory (union-theories '(s14-special-sampled-role-checks-p s14-intake-history-addresses
          (:e s14-special-fetch-role-p)
          unsigned-byte-p integer-range-p natp ifix nth (:e bitp) (:e nth) (:e zp) (:e binary-+)
          (:e s14-fetch-tape-lane) (:e len) (:e expt) (:e natp) (:e equal)
          (:e <) (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-pc-zero-tape-contact-completes-the-v2-held-fetch-predicate
  (implies (and (s14-special-sampled-role-checks-p :tape argument 0 prior rx0 rx1 rx2)
                (equal (cadr ghost) (s14-intake-history-addresses 0 prior rx0 rx1)))
    (s14-issue-held-fetch-roles-match-p 0 (s14-intake-age-two-state prior rx0 rx1) rx2 ghost))
  :hints (("Goal"
    :in-theory (union-theories '(s14-issue-held-fetch-roles-match-p s14-special-sampled-role-checks-p
          s14-short-issue-held-sources-p (:e nth) (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-special-exp-fetch-address-is-the-original-clamped-a
   (let* ((at (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)))
          (address (list :rom :exp 0 0 at))
          (value (acl2::tp-read address (acl2::tp-get :ram ref)
                    (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref))))
     (implies (s14-fetch-exp-operand-matches-the-original-read prior rx ref)
       (equal (s14-fetch-exp-reference-argument ref) (list address value))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-exp-index-of s14-fetch-exp-reference-argument
           s14-fetch-exp-operand-matches-the-original-read min max (:e <) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-is-inactive-in-the-first-lookup-fetch-mask
   (implies (or (equal pc 48) (equal pc 76))
     (not (member-equal :exp (s14-operand-fetch-banks-at-age pc 0))))
   :hints (("Goal"
     :in-theory (union-theories '((:e s14-operand-fetch-banks-at-age) (:e member-equal) (:e equal))
        (theory 'minimal-theory))))))

(defthmd s14-original-age-one-exp-row-supplies-intake-and-the-held-issue-lane
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (rom (acl2::stories260k-fixed-rom)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (or (equal pc 48) (equal pc 76))
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-fetch-history-exp-selected-input-p middle rx1 ref1)
                  (equal ref1 (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge rom ref0))))
      (s14-special-sampled-role-checks-p :exp (s14-fetch-exp-reference-argument ref1)
                                        pc prior rx0 rx1 rx2)))
  :hints (("Goal"
    :cases ((equal (s14-exp-index-of
                     (s14-fetch-exp-operand-bits (s14-public-native-high prior 1 rx0) rx1)) 4096))
    :use (s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages
          s14-exp-is-inactive-in-the-first-lookup-fetch-mask
          (:instance s14-qualified-fetch-has-no-ordered-row-for-an-inactive-bank
            (bank :exp) (rx rx0) (ref ref0))
          (:instance s14-special-exp-fetch-address-is-the-original-clamped-a
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (ref ref1))
          (:instance s14-selected-age-one-exp-read-supplies-the-issue-payload-and-retained-lane
            (ram (acl2::tp-get :ram ref1)) (tape (acl2::tp-get :tape ref1)))
          (:instance s14-fit14-exp-row-carries-the-clamped-address-and-original-value
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1)
            (ram (acl2::tp-get :ram ref1)) (tape (acl2::tp-get :tape ref1)))
          (:instance s14-qualified-fetch-saves-the-exact-active-lane-index-and-data
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (ref ref1)
            (lane-index (if (equal (s14-exp-index-of
                                    (s14-fetch-exp-operand-bits (s14-public-native-high prior 1 rx0) rx1))
                                   4096) 45 44)))
          (:instance s14-special-source-and-retained-row-supply-the-two-operand-consumers
            (bank :exp)
            (lane-index (if (equal (s14-exp-index-of
                                    (s14-fetch-exp-operand-bits (s14-public-native-high prior 1 rx0) rx1))
                                   4096) 45 44))
            (address (car (s14-fetch-exp-reference-argument ref1)))
            (value (cadr (s14-fetch-exp-reference-argument ref1)))
            (reads0 (s14-intake-ordered-rows pc prior rx0))
            (reads1 (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1))))
    :in-theory (union-theories '(s14-special-sampled-role-checks-p s14-intake-history-addresses
          (:e s14-special-fetch-role-p)
          s14-fetch-history-exp-selected-input-p
          (:e s14-fetch-exp-lane) (:e len) (:e natp) (:e equal)
          (:e <) (:e nth) (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-original-kv-row-supplies-intake-and-the-held-issue-lane
  (let ((rom (acl2::stories260k-fixed-rom)))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history 1 rom)
                  (s14-native-legal-control-statep prior) (s14-kv-depth-bits-known prior))
      (s14-special-sampled-role-checks-p (s14-intake-kv-role v)
        (s14-intake-kv-original-argument history 1 rom)
        (s14-intake-kv-pc v) prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use ((:instance s14-fetch-history-kv-provider-is-the-exact-fitted-intake-source (start 1))
          s14-reached-kv-special-argument-satisfies-the-fetch-intake-contact)
    :in-theory (union-theories '(s14-special-sampled-role-checks-p)
       (theory 'minimal-theory)))))

(defthmd s14-reached-pc-zero-tape-prefix-supplies-the-original-held-role
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)) (tape (acl2::tp-get :tape ref)))
    (implies (and (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                  (s14-intake-prefix-p prior rx0 rx1 rx2 0 i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                  (m5d-tap-read-typed prior rx0)
                  (natp pos) (< pos (len tape)) (unsigned-byte-p 9 (nth pos tape)))
      (s14-special-sampled-role-checks-p :tape (list (list :tape pos) (nth pos tape))
                                        0 prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank :x) (probe 0))
          (:instance s14-pc-zero-original-tape-row-supplies-intake-and-the-held-issue-lane
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '((:e assoc-equal) (:e natp)) (theory 'minimal-theory)))))

(defthmd s14-reached-exp-old-a-supplies-the-original-age-one-held-role
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref0 (caddr old))
       (extended (append history (list (list 1 rx0))))
       (old1 (s14-fetch-storage-prefix :x extended powerup))
       (middle (car old1)) (ref1 (caddr old1)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (or (equal pc 48) (equal pc 76))
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-scratch-service-history-inputs extended 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase (list 1 rx1) ref1) :run)
                  (s14-live-original-exp-operand-bits-match-p middle ref1 rom))
      (s14-special-sampled-role-checks-p :exp (s14-fetch-exp-reference-argument ref1)
                                        pc prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use ((:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
            (bank :x) (pins (list 1 rx0)))
          (:instance s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup)))
            (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))))
          (:instance s14-reached-age-one-exp-input-uses-the-exact-old-a-bits
            (history (append history (list (list 1 rx0)))) (rx rx1))
          (:instance s14-original-age-one-exp-row-supplies-intake-and-the-held-issue-lane
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup)))
            (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))
            (edge (1+ (len history)))))
    :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p acl2::m5ds-next
          mv-nth (:e mv-nth) (:e zp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
