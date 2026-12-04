; Check all selected exception operands at the literal age-two ISSUE.
(in-package "SV")

(include-book "native-joint-issue-exception-banks" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-issue-address-domain" :dir :fit14-store-stage
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defun s14-all-issue-role-names-are-routed-through (n)
   (if (zp n)
       t
     (let ((pc (1- n)))
       (and (subsetp-equal (s14-role-names (cadr (nth pc *s14-native-observer-roles*)))
             (cons :immediate (append (s14-operand-fetch-banks-at-age pc 0)
                                      (s14-operand-fetch-banks-at-age pc 1))))
            (s14-all-issue-role-names-are-routed-through pc))))))

(local (assert-event (s14-all-issue-role-names-are-routed-through 104)))

(local
 (defthmd s14-an-issue-role-is-immediate-or-in-the-two-selected-bank-lists
   (implies (and (natp n) (natp pc) (< pc n) (s14-all-issue-role-names-are-routed-through n))
     (subsetp-equal (s14-role-names (cadr (nth pc *s14-native-observer-roles*)))
       (cons :immediate (append (s14-operand-fetch-banks-at-age pc 0)
                                (s14-operand-fetch-banks-at-age pc 1)))))
   :hints (("Goal" :induct (s14-all-issue-role-names-are-routed-through n)
     :in-theory (e/d (s14-all-issue-role-names-are-routed-through)
                      (s14-operand-fetch-banks-at-age s14-role-names subsetp-equal)))
    ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-qualified-fetch-positions-and-the-issued-arguments-share-the-entry-transaction
   (b* ((middle (s14-public-native-high prior 1 rx0))
        (rom (acl2::stories260k-fixed-rom))
        (ref1 (acl2::m5ds-next (list 1 rx0) edge rom ref0))
        (ref2 (acl2::m5ds-next (list 1 rx1) (1+ edge) rom ref1))
        (roles (cadr (nth pc *s14-native-observer-roles*)))
        (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
              (acl2::tp-get :ram ref0) rom (acl2::tp-get :tape ref0))))
     (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                   (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                   (s14-fetch-reference-cursor-aligned-p prior ref0)
                   (s14-fetch-reference-cursor-aligned-p middle ref1))
       (and (equal (acl2::tp-get :txn ref2) tx)
            (equal (s14-fetch-history-positions-at-clock prior ref0)
                   (s14-fetch-history-positions roles (cadr tx)))
            (equal (s14-fetch-history-positions-at-clock middle ref1)
                   (s14-fetch-history-positions roles (cadr tx))))))
   :hints (("Goal"
     :use (s14-intake-legal-released-prefix-reaches-the-actual-issue-view
           (:instance s14-fetch-history-aligned-phase-has-the-literal-template-transaction (ref ref0))
           (:instance s14-fetch-history-aligned-phase-has-the-literal-template-transaction
             (prior (s14-public-native-high prior 1 rx0))
             (ref (acl2::m5ds-next (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref0)))
           (:instance s14-fetch-original-clock-advances-age-and-keeps-the-transaction
             (rx rx0) (ref ref0) (rom (acl2::stories260k-fixed-rom)))
           (:instance s14-fetch-original-clock-advances-age-and-keeps-the-transaction
             (rx rx1) (edge (1+ edge)) (rom (acl2::stories260k-fixed-rom))
             (ref (acl2::m5ds-next (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref0))))
     :in-theory (union-theories '(s14-intake-prefix-p s14-fetch-qualified-observer-phase-p
           s14-fetch-history-positions-at-clock acl2::m5ds-next nth mv-nth (:e mv-nth)
           (:e zp) (:e nfix) (:e binary-+) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exception-intake-types-the-actual-loop-index
   (let ((issue (s14-intake-age-two-state prior rx0 rx1)))
     (implies (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
       (and (natp pc) (< pc 104)
            (equal (nth 4 (m5d-vg-cursor-view issue)) i)
            (unsigned-byte-p 9 i))))
   :hints (("Goal"
     :use (s14-intake-legal-released-prefix-reaches-the-actual-issue-view
           (:instance s14-active-issue-cursor-digits-fit-the-packed-destination-domain
             (view (list 1 0 pc 2 i j k ell pos limit))))
     :in-theory (union-theories '(unsigned-byte-p integer-range-p natp nth
           (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-literal-fetch-successor-covers-all-nonimmediate-issue-roles
   (b* ((rom (acl2::stories260k-fixed-rom))
        (middle (s14-public-native-high prior 1 rx0))
        (ref1 (acl2::m5ds-next (list 1 rx0) edge rom ref0))
        (roles (cadr (nth pc *s14-native-observer-roles*))))
     (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                   (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                   (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                   (s14-fetch-reference-cursor-aligned-p prior ref0)
                   (s14-fetch-reference-cursor-aligned-p middle ref1))
       (s14-fetch-history-roles-have-read-or-immediate-p roles
         (s14-intake-ordered-rows pc prior rx0) (s14-intake-ordered-rows pc middle rx1))))
   :hints (("Goal"
     :use ((:instance s14-fetch-history-every-role-is-immediate-or-has-a-scheduled-observer-row
             (ref ref0)))
     :in-theory (union-theories '(acl2::m5ds-next mv-nth (:e mv-nth))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-age-two-issue-discharges-the-original-exception-operand-checks
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref0 (caddr old))
       (extended (append history (list (list 1 rx0))))
       (new (s14-fetch-storage-prefix :x extended powerup))
       (middle (car new)) (ref1 (caddr new))
       (rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (edge (1+ (len history)))
       (ref2 (acl2::m5ds-next (list 1 rx1) (1+ edge) rom ref1))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (args (cadr (acl2::tp-get :txn ref2))))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-fetch-reference-cursor-aligned-p prior ref0)
                  (s14-fetch-reference-cursor-aligned-p middle ref1)
                  (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (s14-scratch-service-history-inputs extended 1 rom initial (acl2::tp-reset))
                  (equal (acl2::m5ds-phase (list 1 rx0) ref0) :run)
                  (equal (acl2::m5ds-phase (list 1 rx1) ref1) :run)
                  (s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :exp) history powerup rx0)
                  (s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :exp) extended powerup rx1)
                  (s14-fetch-history-fitted-bank-data-p prior rx0 ref0)
                  (s14-fetch-history-fitted-bank-data-p middle rx1 ref1)
                  (s14-fitted-owner-inputs-known issue 1 rx2))
      (s14-issue-exception-operand-checks-p roles args pc prior rx0 rx1 rx2)))
  :hints (("Goal"
    :use ((:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
            (bank :x) (pins (list 1 rx0)))
          (:instance s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup)))
            (ref1 (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))))
          (:instance s14-exception-intake-types-the-actual-loop-index
            (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-an-issue-role-is-immediate-or-in-the-two-selected-bank-lists (n 104))
          s14-every-fitted-issue-site-has-the-original-role-partition
          s14-fetch-history-every-observed-site-has-its-exact-literal-roles
          (:instance s14-literal-fetch-successor-covers-all-nonimmediate-issue-roles
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup))) (edge (1+ (len history))))
          (:instance s14-qualified-fetch-positions-and-the-issued-arguments-share-the-entry-transaction
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref0 (caddr (s14-fetch-storage-prefix :x history powerup))) (edge (1+ (len history))))
          (:instance s14-fetch-history-ordered-intake-rows-preserve-the-bank-data
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))) (rx rx0))
          (:instance s14-fetch-history-ordered-intake-rows-preserve-the-bank-data
            (prior (car (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x (append history (list (list 1 rx0))) powerup))) (rx rx1))
          (:instance s14-selected-reached-special-captures-supply-the-scheduled-issue-rows
            (banks (s14-role-names (cadr (nth pc *s14-native-observer-roles*)))))
          (:instance s14-original-issue-template-checks-every-immediate-position
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (rom (acl2::stories260k-fixed-rom))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup)))))
          (:instance s14-checked-sampled-positions-establish-the-issue-exception-operands
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (roles (cadr (nth pc *s14-native-observer-roles*)))
            (args (cadr (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
                          (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup)))
                          (acl2::stories260k-fixed-rom)
                          (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup))))))
            (provider-banks *s14-fetch-history-banks*)
            (scheduled-banks (s14-role-names (cadr (nth pc *s14-native-observer-roles*))))))
    :in-theory (union-theories '(acl2::subsetp-refl (:e equal) (:e natp)
          (:e s14-all-issue-role-names-are-routed-through) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
