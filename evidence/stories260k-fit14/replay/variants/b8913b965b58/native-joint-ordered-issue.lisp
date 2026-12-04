; Join the original ordered operands at the actual age-two ISSUE edge.
(in-package "SV")

(include-book "native-joint-ordered-issue-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-issue-fetch-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-issue-sampled-operand-rows-supply-fitted-fetch-bank-data
  (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
         (age (nfix (acl2::tp-get :age ref)))
         (positions (s14-fetch-history-positions-at-clock prior ref)))
    (implies (s14-issue-sampled-operand-rows-p positions
                (s14-fetch-observer-table-rows pc age prior rx))
             (s14-fetch-history-fitted-bank-data-p prior rx ref)))
  :hints (("Goal"
    :use ((:instance s14-issue-sampled-operand-rows-supply-the-bank-providers
            (banks *s14-fetch-history-banks*)
            (positions (s14-fetch-history-positions-at-clock prior ref))
            (rows (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view prior))
                     (nfix (acl2::tp-get :age ref)) prior rx))))
    :in-theory (union-theories '(s14-fetch-history-fitted-bank-data-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-issue-providers-for-an-extended-bank-list-include-its-prefix
   (implies (s14-fetch-history-bank-providers-p (append banks extra) positions rows)
            (s14-fetch-history-bank-providers-p banks positions rows))
   :hints (("Goal"
     :induct (len banks)
     :in-theory (union-theories '(s14-fetch-history-bank-providers-p binary-append len endp
                                  (:e endp) car-cons cdr-cons)
                   (theory 'minimal-theory))))))

(local
 (defthmd s14-sampled-issue-entry-clears-the-ordinary-row-obligation
   (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
          (positions (s14-fetch-history-positions-at-clock prior ref))
          (rows (s14-intake-ordered-rows pc prior rx)))
     (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                   (s14-fetch-history-fitted-bank-data-p prior rx ref))
              (s14-fetch-history-bank-providers-p *s14-effect-banks* positions rows)))
   :hints (("Goal"
     :use (s14-fetch-history-ordered-intake-rows-preserve-the-bank-data
           (:instance s14-issue-providers-for-an-extended-bank-list-include-its-prefix
             (banks *s14-effect-banks*) (extra '(:tape :weights :rotary :kc :vc :exp :immediate))
             (positions (s14-fetch-history-positions-at-clock prior ref))
             (rows (s14-intake-ordered-rows (nth 2 (m5d-vg-cursor-view prior)) prior rx))))
     :in-theory (union-theories '((:e binary-append)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-checked-issue-fetch-clocks-identify-the-entry-positions
   (b* ((middle (s14-public-native-high prior 1 rx0))
        (rom (acl2::stories260k-fixed-rom))
        (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
              (acl2::tp-get :ram ref0) rom (acl2::tp-get :tape ref0))))
     (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                   (s14-fetch-reference-cursor-aligned-p prior ref0)
                   (s14-fetch-reference-cursor-aligned-p middle ref1))
       (and (natp pc) (< pc 104)
            (equal (nth 2 (m5d-vg-cursor-view prior)) pc)
            (equal (nth 2 (m5d-vg-cursor-view middle)) pc)
            (equal (nfix (acl2::tp-get :age ref0)) 0)
            (equal (nfix (acl2::tp-get :age ref1)) 1)
            (equal (s14-fetch-history-positions-at-clock prior ref0)
                   (s14-fetch-history-positions (cadr (nth pc *s14-native-observer-roles*)) (cadr tx)))
            (s14-fetch-history-argument-shape-p (cadr (nth pc *s14-native-observer-roles*)) (cadr tx)))))
   :hints (("Goal"
     :use (s14-intake-legal-released-prefix-reaches-the-actual-issue-view
           (:instance s14-fetch-history-aligned-phase-has-the-literal-template-transaction (ref ref0))
           (:instance s14-fetch-history-aligned-phase-has-the-literal-template-transaction
             (prior (s14-public-native-high prior 1 rx0)) (ref ref1))
           (:instance s14-fetch-history-original-arguments-have-the-observed-positional-shape
             (ram (acl2::tp-get :ram ref0)) (rom (acl2::stories260k-fixed-rom))
             (tape (acl2::tp-get :tape ref0))))
     :in-theory (union-theories '(s14-intake-prefix-p s14-fetch-qualified-observer-phase-p
           s14-fetch-history-positions-at-clock nth (:e zp) (:e equal) (:e nfix) (:e binary-+)
           car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-qualified-fetch-operand-positions-supply-both-issue-contact-lists
  (b* ((rom (acl2::stories260k-fixed-rom))
       (middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (ref1 (acl2::m5ds-next (list 1 rx0) edge rom ref0))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (args (cadr (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
                   (acl2::tp-get :ram ref0) rom (acl2::tp-get :tape ref0)))))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-fetch-reference-cursor-aligned-p prior ref0)
                  (s14-fetch-reference-cursor-aligned-p middle ref1)
                  (s14-fetch-history-fitted-bank-data-p prior rx0 ref0)
                  (s14-ordinary-fetch-known-source-cells-p roles prior rx0)
                  (s14-issue-exception-operand-checks-p roles args pc prior rx0 rx1 rx2))
      (and (s14-issue-role-partition-p roles)
           (s14-fetch-history-argument-shape-p roles args)
           (s14-fetch-history-intake-contacts-p roles args
              (s14-intake-ordered-rows pc prior rx0) prior rx0 rx1 rx2)
           (s14-short-issue-held-sources-p roles (s14-intake-history-addresses pc prior rx0 rx1)
              (s14-public-native-pre issue 1 rx2)
              (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))))
  :hints (("Goal"
    :use ((:instance s14-checked-issue-fetch-clocks-identify-the-entry-positions
            (ref1 (acl2::m5ds-next (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref0)))
          (:instance s14-fetch-history-every-role-is-immediate-or-has-a-scheduled-observer-row (ref ref0))
          s14-every-fitted-issue-site-has-the-original-role-partition
          (:instance s14-sampled-issue-entry-clears-the-ordinary-row-obligation (rx rx0) (ref ref0))
          (:instance s14-issue-exception-operands-supply-their-ordered-intake-and-held-roles
            (roles (cadr (nth pc *s14-native-observer-roles*)))
            (args (cadr (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
                     (acl2::tp-get :ram ref0) (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref0)))))
          (:instance s14-ordinary-fetch-provides-the-intake-and-observed-issue-roles
            (ref1 (acl2::m5ds-next (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref0))
            (roles (cadr (nth pc *s14-native-observer-roles*)))
            (args (cadr (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
                     (acl2::tp-get :ram ref0) (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref0))))))
    :in-theory (union-theories '(acl2::m5ds-next (:e mv-nth) mv-nth) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthm s14-actual-issue-witness-retains-the-literal-transaction-and-trail
   (b* (((list entry source source-ghost first-edge r0 r1) witness)
        (rom (acl2::stories260k-fixed-rom))
        (middle (s14-public-native-high entry 1 r0))
        (source1 (acl2::m5ds-next (list 1 r0) first-edge rom source))
        (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
              (acl2::tp-get :ram source) rom (acl2::tp-get :tape source))))
     (implies (and (acl2::tp-get :plan ref)
                   (equal (acl2::tp-get :age ref) 2)
                   (s14-actual-two-fetch-path-p witness prior ghost edge rom ref)
                   (s14-intake-prefix-p entry r0 r1 rx pc i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p entry r0 source)
                   (s14-fetch-qualified-observer-phase-p middle r1 source1)
                   (s14-fetch-reference-cursor-aligned-p entry source)
                   (equal (car source-ghost) (acl2::tp-get :owner source)))
       (and (equal (acl2::tp-get :txn ref) tx)
            (equal prior (s14-intake-age-two-state entry r0 r1))
            (equal (cadr ghost) (s14-intake-history-addresses pc entry r0 r1)))))
   :rule-classes nil
   :hints (("Goal"
     :use ((:instance s14-fetch-history-age-two-transaction-is-the-actual-original-slot
             (prior (car witness)) (ref (cadr witness)) (ghost (caddr witness))
             (edge (cadddr witness)) (rx0 (car (cddddr witness)))
             (rx1 (cadr (cddddr witness))) (rx2 rx)))
     :in-theory (union-theories '(s14-actual-two-fetch-path-p s14-released-fetch-step-ghost
           s14-fetch-observer-rise s14-intake-age-two-state acl2::m5ds-next
           acl2::nfix-when-natp mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e nfix)
           (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

; The row hypotheses are per-position address and sampled-word equalities.
; The remaining operand hypotheses are the ordinary first-read word widths,
; each special sampled role's contacts, and each literal/index conversion.
(defthmd s14-actual-age-two-operand-checks-supply-ordered-intake-and-held-issue-roles
  (b* (((list entry source source-ghost first-edge r0 r1) witness)
       (rom (acl2::stories260k-fixed-rom))
       (middle (s14-public-native-high entry 1 r0))
       (source1 (acl2::m5ds-next (list 1 r0) first-edge rom source))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (args (cadr (acl2::tp-get :txn ref))))
    (implies (and (acl2::tp-get :plan ref)
                  (equal (acl2::tp-get :age ref) 2)
                  (s14-actual-two-fetch-path-p witness prior ghost edge rom ref)
                  (s14-intake-prefix-p entry r0 r1 rx pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p entry r0 source)
                  (s14-fetch-qualified-observer-phase-p middle r1 source1)
                  (s14-fetch-reference-cursor-aligned-p entry source)
                  (s14-fetch-reference-cursor-aligned-p middle source1)
                  (equal (car source-ghost) (acl2::tp-get :owner source))
                  (s14-issue-sampled-operand-rows-p (s14-fetch-history-positions-at-clock entry source)
                    (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view entry))
                      (nfix (acl2::tp-get :age source)) entry r0))
                  (s14-issue-sampled-operand-rows-p (s14-fetch-history-positions-at-clock middle source1)
                    (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view middle))
                      (nfix (acl2::tp-get :age source1)) middle r1))
                  (s14-ordinary-fetch-known-source-cells-p roles entry r0)
                  (s14-issue-exception-operand-checks-p roles args pc entry r0 r1 rx))
      (and (s14-issue-role-partition-p roles)
           (s14-fetch-history-argument-shape-p roles args)
           (s14-issue-ordered-fetch-intake-p entry r0 r1 rx pc i j k ell pos limit ghost rom ref)
           (s14-issue-held-fetch-roles-match-p pc prior rx ghost))))
  :hints (("Goal"
    :use (s14-actual-issue-witness-retains-the-literal-transaction-and-trail
          s14-the-recorded-two-fetch-path-supplies-the-issue-intake-and-its-actual-ghost
          (:instance s14-issue-sampled-operand-rows-supply-fitted-fetch-bank-data
            (prior (car witness)) (rx (car (cddddr witness))) (ref (cadr witness)))
          (:instance s14-issue-sampled-operand-rows-supply-fitted-fetch-bank-data
            (prior (s14-public-native-high (car witness) 1 (car (cddddr witness))))
            (rx (cadr (cddddr witness)))
            (ref (acl2::m5ds-next (list 1 (car (cddddr witness))) (cadddr witness)
                    (acl2::stories260k-fixed-rom) (cadr witness))))
          (:instance s14-qualified-fetch-operand-positions-supply-both-issue-contact-lists
            (prior (car witness)) (ref0 (cadr witness)) (edge (cadddr witness))
            (rx0 (car (cddddr witness))) (rx1 (cadr (cddddr witness))) (rx2 rx)))
    :in-theory (union-theories '(s14-issue-held-fetch-roles-match-p)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
