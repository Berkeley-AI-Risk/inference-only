; Select the ROM lane by the same strobe and bank number that the FETCH event saves.
(in-package "SV")

(include-book "native-special-fetch-rom" :dir :fit14-special-fitted
              :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-sampled" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(local
 (defthmd s14-special-string-strobe-is-its-physical-bit
   (implies (and (svex-env-p snapshot) (stringp wire)
                 (bitp (s14-probe-bit wire snapshot)))
     (equal (svex-env-lookup wire snapshot) (s14-probe-bit wire snapshot)))
   :hints (("Goal" :cases ((hons-assoc-equal wire snapshot))
     :in-theory (enable s14-probe-bit hons-get svex-env-lookup svar-fix bitp)))))

(defthmd s14-special-rom-request-is-the-actual-scheduled-strobe
  (let* ((lane (s14-special-rom-lane role bank))
         (wire (nth 2 lane))
         (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (s14-special-rom-bank-p role bank) (bitp (s14-probe-bit wire pre)))
      (equal (svex-eval (s14-special-rom-request role bank) (s14-public-native-base 1 rx prior))
             (s14-probe-bit wire pre))))
  :hints (("Goal"
    :use (s14-special-rom-lane-is-the-fitted-signed-event-lane
          s14-fetch-before-and-after-are-native-contact-environments
          (:instance s14-special-string-strobe-is-its-physical-bit
            (wire (nth 2 (s14-special-rom-lane role bank)))
            (snapshot (s14-public-native-pre prior 1 rx)))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
            (wire (nth 2 (s14-special-rom-lane role bank))) (rst 1)))
    :in-theory (union-theories '(s14-special-rom-request s14-special-rom-lane
          s14-fetch-weight-request-term s14-fetch-rotary-request-term (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-special-numeric-probe-word-fits-all-of-its-pins
   (implies (natp (s14-probe-word wires snapshot))
     (unsigned-byte-p (len wires) (s14-probe-word wires snapshot)))
   :hints (("Goal"
     :induct (s14-probe-word wires snapshot)
     :in-theory (e/d (s14-probe-word unsigned-byte-p integer-range-p len expt natp bitp)
                    (s14-probe-bit))))))

(defthmd s14-special-rom-active-row-and-its-numeric-word-qualify-capture
  (let* ((lane (s14-special-rom-lane role bank))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx)))
    (implies (and (s14-special-rom-bank-p role bank) (bitp rx)
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (integerp (s14-lane-word lane nil post)))
      (s14-special-rom-sampled-capture-p role bank prior rx)))
  :hints (("Goal"
    :use (s14-special-rom-request-is-the-actual-scheduled-strobe
          s14-special-rom-lane-is-the-fitted-signed-event-lane
          (:instance s14-fetch-compiled-post-vector-preserves-the-observer-word
            (wires (nth 6 (s14-special-rom-lane role bank))))
          (:instance s14-special-numeric-probe-word-fits-all-of-its-pins
            (wires (nth 6 (s14-special-rom-lane role bank)))
            (snapshot (s14-public-native-post prior 1 rx))))
    :in-theory (union-theories '(s14-special-rom-sampled-capture-p s14-special-fetch-post-word
          s14-snapshot-classify-strobes s14-lane-word natp (:e bitp) (:e equal)
          (:e integerp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-special-rom-inactive-bank-has-its-actual-read-strobe-off
  (implies (and (s14-special-rom-bank-p role bank)
                (s14-fetch-qualified-observer-phase-p prior rx ref)
                (not (member-equal role (s14-operand-fetch-banks-at-age
                        (nth 2 (m5d-vg-cursor-view prior)) (nfix (acl2::tp-get :age ref))))))
    (equal (svex-eval (s14-special-rom-request role bank) (s14-public-native-base 1 rx prior)) 0))
  :hints (("Goal"
    :use (s14-special-rom-lane-is-the-fitted-signed-event-lane
          s14-special-rom-request-is-the-actual-scheduled-strobe
          (:instance s14-qualified-fetch-disables-the-real-read-of-an-inactive-lane
            (idx (s14-special-rom-lane-index role bank))))
    :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-special-weight-disabled-mask-is-true-for-each-bank-in-range
   (implies (and (natp count) (<= count 16)
                 (s14-fetch-qualified-observer-phase-p prior rx ref)
                 (not (member-equal :weights (s14-operand-fetch-banks-at-age
                        (nth 2 (m5d-vg-cursor-view prior)) (nfix (acl2::tp-get :age ref))))))
     (s14-reached-arithmetic-tests-pass-p (s14-special-weight-disabled-terms count)
                                         (s14-public-native-base 1 rx prior)))
   :hints (("Goal"
     :induct (s14-special-weight-disabled-terms count)
     :in-theory (e/d (s14-special-weight-disabled-terms s14-reached-arithmetic-tests-pass-p
                  s14-arithmetic-eval-case-equal s14-reached-arithmetic-eval-integer
                  s14-special-rom-bank-p)
                 (s14-fetch-qualified-observer-phase-p s14-operand-fetch-banks-at-age
                  s14-special-rom-request s14-public-native-base)))
     ("Subgoal *1/2"
      :use ((:instance s14-special-rom-inactive-bank-has-its-actual-read-strobe-off
               (role :weights) (bank (1- count))))))))

(defthmd s14-special-rom-inactive-fetch-mask-supplies-the-hold-clock
  (implies (and (s14-special-rom-bank-p role bank)
                (s14-fetch-qualified-observer-phase-p prior rx ref)
                (not (member-equal role (s14-operand-fetch-banks-at-age
                        (nth 2 (m5d-vg-cursor-view prior)) (nfix (acl2::tp-get :age ref))))))
    (s14-special-rom-sampled-quiet-p role bank prior rx))
  :hints (("Goal"
    :use (s14-special-rom-inactive-bank-has-its-actual-read-strobe-off
          (:instance s14-special-weight-disabled-mask-is-true-for-each-bank-in-range (count 16))
          (:instance s14-reached-arithmetic-successful-tests-enable-the-guard
            (tests (s14-special-weight-disabled-terms 16)) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-special-rom-sampled-quiet-p s14-special-weight-no-requests
          s14-fetch-qualified-observer-phase-p (:e equal) (:e natp) (:e <))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-qualified-fetch-records-the-live-fitted-rom-lane
   (b* ((lane (s14-special-rom-lane role bank))
        (index (s14-special-rom-lane-index role bank))
        (pre (s14-public-native-pre prior 1 rx))
        (post (s14-public-native-post prior 1 rx))
        (pc (nth 2 (m5d-vg-cursor-view prior))))
     (implies (and (s14-special-rom-bank-p role bank)
                   (s14-fetch-qualified-observer-phase-p prior rx ref)
                   (equal (s14-probe-bit (nth 2 lane) pre) 1))
       (and (s14-special-fetch-role-p role) (bitp rx) (consp lane)
            (equal lane (nth index acl2::*s14-native-event-lanes*))
            (equal (assoc-equal role (s14-intake-ordered-rows pc prior rx))
                   (list role index (s14-lane-address lane nil pre) (s14-lane-word lane nil post))))))
   :hints (("Goal"
     :use (s14-special-rom-lane-is-the-fitted-signed-event-lane
           (:instance s14-qualified-fetch-saves-the-exact-active-lane-index-and-data
             (lane-index (s14-special-rom-lane-index role bank))))
     :in-theory (union-theories '(s14-special-rom-bank-p s14-special-fetch-role-p
           s14-fetch-qualified-observer-phase-p member-equal (:e member-equal)
           (:e equal) (:e consp) (:e len) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-original-age-zero-rom-sample-and-later-mask-supply-the-two-role-checks
  (b* ((lane (s14-special-rom-lane role bank))
       (middle (s14-public-native-high prior 1 rx0))
       (pre (s14-public-native-pre prior 1 rx0))
       (post (s14-public-native-post prior 1 rx0))
       (value (s14-lane-word lane nil post))
       (argument (list (s14-lane-address lane nil pre) value)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-special-rom-bank-p role bank)
                  (equal (s14-probe-bit (nth 2 lane) pre) 1) (integerp value)
                  (not (member-equal role (s14-operand-fetch-banks-at-age pc 1))))
      (s14-special-sampled-role-checks-p role argument pc prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use (s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages
          (:instance s14-qualified-fetch-records-the-live-fitted-rom-lane (rx rx0) (ref ref0))
          (:instance s14-special-rom-active-row-and-its-numeric-word-qualify-capture (rx rx0))
          (:instance s14-special-rom-inactive-fetch-mask-supplies-the-hold-clock
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (ref ref1))
          s14-age-zero-rom-capture-and-age-one-hold-supply-the-special-intake
          (:instance s14-special-source-and-retained-row-supply-the-two-operand-consumers
            (bank role) (lane-index (s14-special-rom-lane-index role bank))
            (address (s14-lane-address (s14-special-rom-lane role bank) nil
                                       (s14-public-native-pre prior 1 rx0)))
            (value (s14-lane-word (s14-special-rom-lane role bank) nil
                                  (s14-public-native-post prior 1 rx0)))
            (reads0 (s14-intake-ordered-rows pc prior rx0))
            (reads1 (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1))))
    :in-theory (union-theories '(s14-special-sampled-role-checks-p s14-intake-history-addresses
          (:e equal) (:e member-equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-original-age-one-weight-sample-supplies-the-embedding-role-checks
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (lane (s14-special-rom-lane :weights bank))
       (pre (s14-public-native-pre middle 1 rx1))
       (post (s14-public-native-post middle 1 rx1))
       (value (s14-lane-word lane nil post))
       (argument (list (s14-lane-address lane nil pre) value)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 1 i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-special-rom-bank-p :weights bank)
                  (equal (s14-probe-bit (nth 2 lane) pre) 1) (integerp value))
      (s14-special-sampled-role-checks-p :weights argument 1 prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use ((:instance s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages (pc 1))
          (:instance s14-qualified-fetch-records-the-live-fitted-rom-lane
            (role :weights) (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (ref ref1))
          (:instance s14-qualified-fetch-has-no-ordered-row-for-an-inactive-bank
            (bank :weights) (ref ref0) (rx rx0))
          (:instance s14-special-rom-active-row-and-its-numeric-word-qualify-capture
            (role :weights) (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          s14-age-one-weight-capture-supplies-embedding-at-the-physical-issue-edge
          (:instance s14-special-source-and-retained-row-supply-the-two-operand-consumers
            (bank :weights) (lane-index (s14-special-rom-lane-index :weights bank))
            (address (s14-lane-address (s14-special-rom-lane :weights bank) nil
                       (s14-public-native-pre (s14-public-native-high prior 1 rx0) 1 rx1)))
            (value (s14-lane-word (s14-special-rom-lane :weights bank) nil
                      (s14-public-native-post (s14-public-native-high prior 1 rx0) 1 rx1)))
            (reads0 (s14-intake-ordered-rows 1 prior rx0))
            (reads1 (s14-intake-ordered-rows 1 (s14-public-native-high prior 1 rx0) rx1))))
    :in-theory (union-theories '(s14-special-sampled-role-checks-p s14-intake-history-addresses
          (:e s14-operand-fetch-banks-at-age)
          (:e equal) (:e member-equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
