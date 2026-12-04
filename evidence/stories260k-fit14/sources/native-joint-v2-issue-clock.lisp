; Connect ordered ISSUE operands to the numbered observer, winner, and retirement.
(in-package "SV")

(include-book "native-joint-v2-issue-clock-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-issue-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-slot-retained-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-issue-provider-join" :dir :fit14-joint
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-winner-intake" :dir :fit14-v2-winner-intake
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))

(local
 (defthmd s14-v2-no-original-slot-ends-at-the-issue-age
   (implies (equal (acl2::tp-get :age ref) 2)
     (and (not (s14-m1-slot-final-p ref rom))
          (not (s14-scratch-original-write-clock rom ref))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-m1-slot-final-p s14-scratch-original-write-clock
           acl2::tp-slot (:e acl2::member-eq) (:e nfix) (:e binary-+) (:e equal)
           car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-v2-issue-samples-and-coordinates-supply-the-retained-slot
   (implies (and (equal slot (list entry entry-ref (list r0 r1)))
                 (equal view (list 1 0 pc 2 i j k ell pos limit))
                 (s14-intake-transaction-prefix-p entry r0 r1 rx pc i j k ell pos limit ram rom tape)
                 (s14-physical-selected-retirement-inputs-p (s14-intake-age-two-state entry r0 r1) rx
                     pc i j k ell pos ram rom tape))
     (s14-fitted-slot-issue-data-p (car slot) (take 3 (append (caddr slot) (list rx)))
         (s14-fitted-slot-coordinates view) rom ram tape))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fitted-slot-issue-data-p s14-fitted-slot-coordinates
           acl2::take acl2::binary-append nth (:e nth) (:e zp) (:e binary-+) (:e equal)
           car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthm s14-v2-the-final-winner-rank-fixes-the-issue-site
   (implies (and (equal (s14-terminal-window-rank view) 0)
                 (equal view (list 1 0 pc 2 i j k ell pos limit)))
     (and (equal pc 102) (equal i 511) (equal j 0) (equal k 0)))
   :rule-classes nil
   :hints (("Goal"
     :use ((:instance s14-terminal-window-rank-identifies-the-exact-cursor (rank 0)))
     :in-theory (union-theories '(nth (:e nth) (:e s14-terminal-window-pc)
           (:e s14-terminal-window-age) (:e natp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-v2-running-age-two-clock-and-numeric-inputs-prove-the-issue-record
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior ghost & & ref & & & fetch & past) prefix)
       ((list entry & & & r0 r1) fetch)
       (view (m5d-vg-cursor-view entry))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view))
       (pins (list 1 rx)))
    (implies (and (bitp rx) (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2)
                  (s14-issue-ordered-fetch-intake-p entry r0 r1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-issue-held-fetch-roles-match-p pc prior rx ghost)
                  (s14-issue-selected-engine-data-p pc prior rx (acl2::tp-get :txn ref))
                  (s14-physical-selected-retirement-inputs-p prior rx pc i j k ell pos
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))
                  (s14-joined-selected-divider-intake-p pins rom prior ref past (list entry r0 r1)))
      (and (s14-v2-prefix-selected-clock-data-p pins rom prefix)
           (s14-v2-selected-current-issue-operands-p pins rom prefix))))
  :hints (("Goal"
    :cases ((equal (s14-terminal-window-rank (m5d-vg-cursor-view (car prefix))) 0))
    :use ((:instance s14-v2-real-age-two-sample-carries-the-qualified-original-intake
             (bank :x) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (bank :x) (pins (list 1 rx)))
          (:instance s14-v2-no-original-slot-ends-at-the-issue-age
             (ref (car (cddddr prefix))) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-v2-issue-samples-and-coordinates-supply-the-retained-slot
             (slot (cadddr (cddddr prefix))) (view (m5d-vg-cursor-view (car prefix)))
             (entry (caar (cddddr (cddddr prefix))))
             (entry-ref (cadar (cddddr (cddddr prefix))))
             (r0 (car (cddddr (car (cddddr (cddddr prefix))))))
             (r1 (cadr (cddddr (car (cddddr (cddddr prefix))))))
             (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (i (nth 4 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (j (nth 5 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (k (nth 6 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (ell (nth 7 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (pos (nth 8 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (limit (nth 9 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (ram (acl2::tp-get :ram (car (cddddr prefix))))
             (tape (acl2::tp-get :tape (car (cddddr prefix))))
             (rom (acl2::stories260k-fixed-rom)))
          s14-v2-original-issue-with-divider-intake-supplies-the-known-clock-words
          (:instance s14-v2-the-final-winner-rank-fixes-the-issue-site
             (view (m5d-vg-cursor-view (car prefix)))
             (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (i (nth 4 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (j (nth 5 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (k (nth 6 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (ell (nth 7 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (pos (nth 8 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (limit (nth 9 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix)))))))
          (:instance s14-reached-final-pc102-intake-supplies-the-original-service-issue-data
             (entry (car (car (cddddr (cddddr prefix)))))
             (rx0 (car (cddddr (car (cddddr (cddddr prefix))))))
             (rx1 (cadr (cddddr (car (cddddr (cddddr prefix))))))
             (rx2 rx) (edge 1) (history (caddr (cddddr (cddddr prefix))))
             (phase (cadddr prefix))
             (ell (nth 7 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (pos (nth 8 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (limit (nth 9 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix)))))))
          (:instance s14-all-104-reached-issue-records-follow-from-the-two-checked-fetches
             (entry (car (car (cddddr (cddddr prefix)))))
             (rx0 (car (cddddr (car (cddddr (cddddr prefix))))))
             (rx1 (cadr (cddddr (car (cddddr (cddddr prefix))))))
             (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (i (nth 4 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (j (nth 5 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (k (nth 6 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (ell (nth 7 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (pos (nth 8 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (limit (nth 9 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (rom (acl2::stories260k-fixed-rom)) (ref (car (cddddr prefix)))
             (edge (caddr prefix)) (phase (cadddr prefix)) (ghost (cadr prefix)))
          s14-v2-running-clock-satisfies-the-common-data-from-its-phase-providers)
    :in-theory (union-theories '(s14-v2-running-provider-data-p s14-v2-prefix-state-p
          s14-v2-selected-current-issue-operands-p s14-original-final-winner-issue-data-p
          s14-joint-public-and-storage-alignment s14-issue-ordered-fetch-intake-p
          s14-m1-active-completion-p m5d-rkv-store-event
          (:e acl2::tp-slot) (:e acl2::member-eq) (:e s14-terminal-window-pc)
          (:e s14-terminal-window-age) (:e nth) (:e nfix) (:e zp)
          (:e acl2::take) (:e acl2::binary-append) (:e equal)
          (:e posp) (:e binary-+) (:e <) car-cons cdr-cons nth nfix natp posp)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
