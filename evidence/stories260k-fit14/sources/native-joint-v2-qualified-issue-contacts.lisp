; Reuse the complete two-FETCH witness at the actual numbered ISSUE sample.
(in-package "SV")

(include-book "native-joint-v2-issue-entry" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetched-ordinary-history" :dir :fit14-rom-context
              :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-ordered-issue-rows" :dir :fit14-v2-ordered-issue
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-v2-issue-exception-contacts-p (rx prefix)
  (b* (((list & & & & ref & & & fetch & &) prefix)
       ((list entry & & & r0 r1) fetch)
       (pc (nth 2 (m5d-vg-cursor-view entry))))
    (s14-issue-exception-operand-checks-p (cadr (nth pc *s14-native-observer-roles*))
      (cadr (acl2::tp-get :txn ref)) pc entry r0 r1 rx)))

(defthmd s14-v2-checked-fetches-and-exception-contacts-supply-literal-issue-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior ghost & & ref & & & fetch & &) prefix)
       ((list entry & & & r0 r1) fetch)
       (view (m5d-vg-cursor-view entry))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (equal (acl2::tp-get :age ref) 2)
                  (s14-ordinary-fetch-witness-retains-known-words-p fetch ref)
                  (s14-v2-issue-exception-contacts-p rx prefix))
      (and (s14-issue-ordered-fetch-intake-p entry r0 r1 rx pc i j k ell pos limit ghost rom ref)
           (s14-issue-held-fetch-roles-match-p pc prior rx ghost))))
  :hints (("Goal"
    :use ((:instance s14-v2-real-age-two-sample-carries-the-qualified-original-intake
             (bank :x) (rom (acl2::stories260k-fixed-rom)))
          (:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins (list 1 rx)) (acl2::s (car (cddddr prefix))))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (pins (list 1 rx)))
          (:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
             (prior (car (car (cddddr (cddddr prefix)))))
             (rx0 (car (cddddr (car (cddddr (cddddr prefix))))))
             (rx1 (cadr (cddddr (car (cddddr (cddddr prefix)))))) (rx2 rx)
             (pc (nth 2 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (i (nth 4 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (j (nth 5 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (k (nth 6 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (ell (nth 7 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (pos (nth 8 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (limit (nth 9 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix))))))))
          (:instance s14-a-checked-fitted-fetch-qualifies-the-individual-issue-rows
             (prior (car (car (cddddr (cddddr prefix)))))
             (rx (car (cddddr (car (cddddr (cddddr prefix))))))
             (ref (cadr (car (cddddr (cddddr prefix))))))
          (:instance s14-a-checked-fitted-fetch-qualifies-the-individual-issue-rows
             (prior (s14-public-native-high (car (car (cddddr (cddddr prefix)))) 1
                       (car (cddddr (car (cddddr (cddddr prefix)))))))
             (rx (cadr (cddddr (car (cddddr (cddddr prefix))))))
             (ref (acl2::m5ds-next (list 1 (car (cddddr (car (cddddr (cddddr prefix))))))
                       (cadddr (car (cddddr (cddddr prefix)))) (acl2::stories260k-fixed-rom)
                       (cadr (car (cddddr (cddddr prefix)))))))
          (:instance s14-actual-age-two-operand-checks-supply-ordered-intake-and-held-issue-roles
             (witness (car (cddddr (cddddr prefix)))) (prior (car prefix))
             (ghost (cadr prefix)) (edge (caddr prefix)) (ref (car (cddddr prefix)))
             (pc (nth 2 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (i (nth 4 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (j (nth 5 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (k (nth 6 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (ell (nth 7 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (pos (nth 8 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (limit (nth 9 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-checked-fetch-sample-p s14-checked-two-fetch-samples-p
          s14-ordinary-fetch-witness-retains-known-words-p s14-v2-issue-exception-contacts-p
          member-equal nth (:e nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
