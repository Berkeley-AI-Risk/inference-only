; Read each original argument position against the one physical row for its bank.
(in-package "SV")

(include-book "native-fetch-observer-join" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-selected-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fetch-row-arguments-depend-only-on-address-and-word
   (implies (and (equal (nth 2 left) (nth 2 right))
                 (equal (nth 3 left) (nth 3 right)))
     (equal (s14-fetch-history-row-matches-arguments left args)
            (s14-fetch-history-row-matches-arguments right args)))
   :hints (("Goal" :induct (len args)
     :in-theory (union-theories '(s14-fetch-history-row-matches-arguments
           (:induction len) endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-fitted-active-lane-supplies-all-shared-argument-positions
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
       (positions (s14-fetch-history-positions-at-clock prior ref))
       (bank (car lane))
       (rows (s14-fetch-observer-table-rows pc age prior rx)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (member-equal lane acl2::*s14-native-event-lanes*)
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (s14-fetch-history-row-matches-arguments
                    (list bank nil (s14-lane-address lane nil pre) (s14-lane-word lane nil post))
                    (s14-fetch-history-bank-arguments bank positions)))
      (s14-fetch-history-bank-provider-p bank positions rows)))
  :hints (("Goal"
    :use (s14-fetch-history-active-lane-delivers-its-address-and-word-to-the-table
          (:instance s14-fetch-row-arguments-depend-only-on-address-and-word
            (args (s14-fetch-history-bank-arguments
                    (car lane) (s14-fetch-history-positions-at-clock prior ref)))
            (left (assoc-equal (car lane)
                    (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view prior))
                      (nfix (acl2::tp-get :age ref)) prior rx)))
            (right (list (car lane) nil
                     (s14-lane-address lane nil (s14-public-native-pre prior 1 rx))
                     (s14-lane-word lane nil (s14-public-native-post prior 1 rx))))))
    :in-theory (union-theories '(s14-fetch-history-bank-provider-p
          nth (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-present-row-key-belongs-to-every-covering-bank-list
   (implies (and (alistp rows) (assoc-equal bank rows)
                 (subsetp-equal (strip-cars rows) banks))
     (member-equal bank banks))
   :hints (("Goal"
     :induct (len rows)
     :in-theory (union-theories '(alistp assoc-equal subsetp-equal strip-cars member-equal
           (:induction len) endp car-cons cdr-cons (:e equal))
        (theory 'minimal-theory))))))

(defthmd s14-inactive-fitted-bank-needs-no-fetch-value
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (rows (s14-fetch-observer-table-rows pc age prior rx)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (not (member-equal bank (s14-operand-fetch-banks-at-age pc age))))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref) rows)))
  :hints (("Goal"
    :use (s14-fetch-history-table-rows-have-the-scheduled-banks
          (:instance s14-fetch-present-row-key-belongs-to-every-covering-bank-list
            (rows (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view prior))
                    (nfix (acl2::tp-get :age ref)) prior rx))
            (banks (s14-operand-fetch-banks-at-age (nth 2 (m5d-vg-cursor-view prior))
                     (nfix (acl2::tp-get :age ref))))))
    :in-theory (union-theories '(s14-fetch-history-bank-provider-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
