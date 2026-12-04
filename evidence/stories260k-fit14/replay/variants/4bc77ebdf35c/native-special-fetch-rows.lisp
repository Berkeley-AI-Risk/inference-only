; Keep the physical lane number from the actual FETCH event through ISSUE.
(in-package "SV")

(include-book "native-special-fetch-clock" :dir :fit14-special-fitted
              :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-issue-held-fetch-roles" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (include-book "std/lists/take" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(local
 (defun s14-special-active-row-index-induction (offset lanes index)
   (if (or (zp offset) (endp lanes)) (list lanes index)
     (s14-special-active-row-index-induction (1- offset) (cdr lanes) (1+ (nfix index))))))

(local
 (defthmd s14-special-active-row-includes-its-literal-index
   (b* ((lane (nth offset lanes))
        (row (list (car lane) (+ index offset) (s14-lane-address lane nil pre)
                   (s14-lane-word lane nil post))))
     (implies (and (natp offset) (natp index) (< offset (len lanes))
                   (equal (s14-probe-bit (nth 2 lane) pre) 1))
       (member-equal row (s14-active-physical-rows lanes index nil pre post))))
   :hints (("Goal"
     :induct (s14-special-active-row-index-induction offset lanes index)
     :in-theory (e/d (s14-active-physical-rows nth len)
                    (s14-probe-bit s14-lane-address s14-lane-word))))))

(local
 (defthmd s14-special-unique-bank-resolves-to-its-entire-active-row
   (implies (and (consp row) (member-equal row rows)
                 (no-duplicatesp-equal (strip-cars rows)))
     (equal (assoc-equal (car row) rows) row))
   :hints (("Goal"
     :induct (len rows)
     :in-theory (enable assoc-equal s14-key-absent-from-row-list)))))

(defthmd s14-qualified-fetch-saves-the-exact-active-lane-index-and-data
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (lane (nth lane-index acl2::*s14-native-event-lanes*))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (natp lane-index) (< lane-index (len acl2::*s14-native-event-lanes*))
                  (consp lane) (equal (s14-probe-bit (nth 2 lane) pre) 1))
      (equal (assoc-equal (car lane) (s14-intake-ordered-rows pc prior rx))
             (list (car lane) lane-index
                   (s14-lane-address lane nil pre) (s14-lane-word lane nil post)))))
  :hints (("Goal"
    :use (s14-fetch-observer-qualified-phases-sample-the-checked-rows
          s14-fetch-intake-rows-are-the-literal-observer-rows
          (:instance s14-special-active-row-includes-its-literal-index
            (lanes acl2::*s14-native-event-lanes*) (index 0) (offset lane-index)
            (pre (s14-public-native-pre prior 1 rx))
            (post (s14-public-native-post prior 1 rx)))
          (:instance s14-special-unique-bank-resolves-to-its-entire-active-row
            (rows (s14-effect-real-fetch-rows (s14-public-native-pre prior 1 rx)
                                              (s14-public-native-post prior 1 rx)))
            (row (list (car (nth lane-index acl2::*s14-native-event-lanes*)) lane-index
                       (s14-lane-address (nth lane-index acl2::*s14-native-event-lanes*) nil
                                         (s14-public-native-pre prior 1 rx))
                       (s14-lane-word (nth lane-index acl2::*s14-native-event-lanes*) nil
                                      (s14-public-native-post prior 1 rx))))))
    :in-theory (union-theories '(s14-effect-real-fetch-rows
          s14-fetch-qualified-observer-phase-p s14-fetch-history-order-preserves-row-lookup
          acl2::unicity-of-0 acl2::fix natp (:e natp) (:e len) (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-qualified-fetch-has-no-ordered-row-for-an-inactive-bank
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (not (member-equal bank (s14-operand-fetch-banks-at-age pc age))))
      (not (assoc-equal bank (s14-intake-ordered-rows pc prior rx)))))
  :hints (("Goal"
    :use (s14-fetch-intake-rows-are-the-literal-observer-rows
          s14-fetch-history-table-rows-have-the-scheduled-banks
          (:instance s14-key-absent-from-row-list
            (key bank) (rows (s14-fetch-observer-table-rows
                             (nth 2 (m5d-vg-cursor-view prior))
                             (nfix (acl2::tp-get :age ref)) prior rx))))
    :in-theory (union-theories '(s14-fetch-history-order-preserves-row-lookup
          acl2::subsetp-member (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-issue-special-held-contact-is-the-literal-retained-fetch-lane
  (b* ((issue (s14-intake-age-two-state prior rx0 rx1))
       (pre (s14-public-native-pre issue 1 rx2))
       (env (s14-public-native-base 1 rx2 issue))
       (lane (nth lane-index acl2::*s14-native-event-lanes*))
       (row (or (assoc-equal bank reads0) (assoc-equal bank reads1))))
    (implies (and (member-eq bank '(:tape :weights :rotary :kc :vc :exp))
                  (equal row (list bank lane-index address value)) lane
                  (equal (s14-lane-word lane nil pre) value)
                  (equal (s14-fast-role-value bank (s14-fast-age-two-payload env)) value))
      (s14-short-issue-held-source-p bank
        (append (s14-address-history reads0) (s14-address-history reads1))
        pre (s14-fast-age-two-payload env))))
  :hints (("Goal"
    :use ((:instance s14-short-issue-keep-address-from-the-earliest-read))
    :in-theory (union-theories '(s14-short-issue-held-source-p s14-role-name
          member-equal acl2::take-of-cons acl2::consp-of-take
          (:e take) (:e nth) (:e len) (:e nfix) (:e zp) (:e posp) (:e <)
          (:e endp) (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
