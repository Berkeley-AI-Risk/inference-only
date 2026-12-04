; Connect the sampled age-two ISSUE to the original transaction and numeric providers.
(in-package "SV")

(include-book "native-joint-v2-issue-entry" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-issue-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-issue-ready-guard" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-issue-domains" :dir :fit14-running-b-issue :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-retained-b-history" :dir :fit14-running-b-foundation :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-iterative-idle" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-exp-retirement-ready" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-issue-held-fetch-roles" :dir :fit14-special-fitted :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defund s14-v2-pc-has-a-certified-issue-engine-p (pc)
   (or (member-equal pc *s14-fast-certified-sites*)
       (member-equal pc *s14-native-product-clock-sites*)
       (member-equal pc (append *s14-root-sites* *s14-div-sites*)))))

(local
 (defun s14-v2-check-issue-engine-sites (count)
   (or (zp count)
       (and (s14-v2-pc-has-a-certified-issue-engine-p (1- count))
            (s14-v2-check-issue-engine-sites (1- count))))))

(local (assert-event (s14-v2-check-issue-engine-sites 104)))

(local
 (defthmd s14-v2-checked-issue-engine-sites-cover-each-pc
   (implies (and (natp pc) (natp count) (< pc count)
                 (s14-v2-check-issue-engine-sites count))
     (s14-v2-pc-has-a-certified-issue-engine-p pc))
   :hints (("Goal" :induct (s14-v2-check-issue-engine-sites count)
            :in-theory (enable s14-v2-check-issue-engine-sites)))))

(defthmd s14-v2-every-valid-pc-has-a-certified-issue-engine
  (implies (and (natp pc) (< pc 104))
    (or (member-equal pc *s14-fast-certified-sites*)
        (member-equal pc *s14-native-product-clock-sites*)
        (member-equal pc (append *s14-root-sites* *s14-div-sites*))))
  :hints (("Goal"
    :use ((:instance s14-v2-checked-issue-engine-sites-cover-each-pc (count 104)))
    :in-theory (union-theories '(s14-v2-pc-has-a-certified-issue-engine-p
                (:e s14-v2-check-issue-engine-sites) (:e natp))
       (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-v2-reached-age-two-issue-has-the-original-reference-site
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & fetch & past) prefix)
       ((list entry & & & r0 r1) fetch)
       (view (m5d-vg-cursor-view entry))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (equal (acl2::tp-get :age ref) 2))
      (and (equal prior (s14-intake-age-two-state entry r0 r1))
           (equal (m5d-vg-cursor-view prior) (list 1 0 pc 2 i j k ell pos limit))
           (s14-issue-reference-at-reached-site-p past pc i j k ell pos limit rom ref))))
  :hints (("Goal"
    :use ((:instance s14-v2-real-age-two-sample-carries-the-qualified-original-intake
             (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (pins (list 1 rx))))
    :in-theory (union-theories '(s14-issue-reference-at-reached-site-p
          s14-fetch-reference-cursor-aligned-p nth (:e nth) (:e zp) (:e binary-+)
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-v2-issue-reference-types-the-fitted-coordinate
   (implies (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref)
     (and (natp pc) (< pc 104) (natp ell) (< ell 5) (natp pos) (< pos 128)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-issue-reference-at-reached-site-p
           acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-v2-issue-engine-code-two-is-lookup
   (equal (equal (s14-op-code op *s14-operation-order*) 2)
          (equal op :lut))
   :hints (("Goal" :in-theory (enable s14-op-code)))))

(local
 (defthmd s14-v2-issue-progress-code-two-comes-from-the-original-cursor
   (implies (and (natp pc) (< pc 104) (natp ell) (< ell 5) (natp pos) (< pos 128)
                 (equal (car (s14-progress-decode pc pos)) 2))
     (equal (acl2::m5d-clock-source-op pc ell pos) :lut))
   :hints (("Goal"
     :use (m5d-live-fitted-decode-is-the-actual-cursor-block
           (:instance s14-v2-issue-engine-code-two-is-lookup
             (op (acl2::m5d-clock-source-op pc ell pos))))
     :in-theory (union-theories '(m5d-model-decode-row acl2::m5d-clock-source-op
           acl2::m5d-within-block (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-v2-issue-prefix-carries-the-arithmetic-state
   (implies (s14-v2-prefix-state-p bank probe rom tape prefix)
     (s14-joined-arithmetic-state-p (car prefix) (car (cddddr prefix))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-v2-prefix-state-p) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-v2-issue-aligned-reference-has-a-live-plan
   (implies (s14-fetch-reference-cursor-aligned-p prior ref)
     (consp (acl2::tp-get :plan ref)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p acl2::m5d-engine-valid)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-v2-issue-root-selector-is-boolean
   (booleanp (s14-iterative-root-site-p pc))
   :hints (("Goal"
     :in-theory (union-theories '(s14-iterative-root-site-p (:e booleanp) (:e equal))
        (theory 'minimal-theory))))))

(local
 (defthmd s14-v2-reached-age-two-issue-supplies-the-selected-engine-guards
   (b* ((rom (acl2::stories260k-fixed-rom))
        ((list prior & & & ref & & & fetch & &) prefix)
        ((list entry & & & & &) fetch)
        (view (m5d-vg-cursor-view entry))
        (pc (nth 2 view)) (pos (nth 8 view)))
     (implies (and (s14-v2-prefix-state-p bank probe rom tape prefix)
                   (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                   (equal (acl2::tp-get :age ref) 2))
       (and (implies (equal (car (s14-progress-decode pc pos)) 2)
              (s14-reached-short-exp-return-p prior rx))
            (s14-reached-iterative-idle-p (s14-iterative-root-site-p pc) prior))))
   :hints (("Goal"
     :use (s14-v2-reached-age-two-issue-has-the-original-reference-site
           (:instance s14-v2-issue-prefix-carries-the-arithmetic-state
             (rom (acl2::stories260k-fixed-rom)))
           (:instance s14-v2-issue-aligned-reference-has-a-live-plan
             (prior (car prefix)) (ref (car (cddddr prefix))))
           (:instance s14-v2-issue-root-selector-is-boolean
             (pc (nth 2 (m5d-vg-cursor-view (car prefix)))))
           (:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (pins (list 1 rx)))
           (:instance s14-v2-issue-reference-types-the-fitted-coordinate
             (history (caddr (cddddr (cddddr prefix))))
             (ref (car (cddddr prefix))) (rom (acl2::stories260k-fixed-rom))
             (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (i (nth 4 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (j (nth 5 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (k (nth 6 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (ell (nth 7 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (pos (nth 8 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
             (limit (nth 9 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix)))))))
           (:instance s14-v2-issue-progress-code-two-comes-from-the-original-cursor
             (pc (nth 2 (m5d-vg-cursor-view (car prefix))))
             (ell (nth 7 (m5d-vg-cursor-view (car prefix))))
             (pos (nth 8 (m5d-vg-cursor-view (car prefix)))))
           (:instance s14-running-original-lookup-opcode-is-the-fitted-template-operation
             (prior (car prefix)) (ref (car (cddddr prefix))) (phase (cadddr prefix))
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx)))
           (:instance s14-reached-original-lookup-issue-supplies-the-physical-exp-return
             (prior (car prefix)) (ref (car (cddddr prefix))))
           (:instance s14-v2-original-age-two-has-both-iterative-engines-idle
             (prior (car prefix)) (ref (car (cddddr prefix)))
             (rootp (s14-iterative-root-site-p (nth 2 (m5d-vg-cursor-view (car prefix)))))))
     :in-theory (union-theories '(nth (:e nth) (:e zp) (:e binary-+) (:e equal) (:e booleanp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-reached-age-two-supplies-numeric-issue-and-retirement-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior ghost & & ref & & & fetch & &) prefix)
       ((list entry & & & r0 r1) fetch)
       (view (m5d-vg-cursor-view entry))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (equal (acl2::tp-get :age ref) 2)
                  (s14-v2-prefix-retains-known-b-p powerup prefix)
                  (s14-issue-ordered-fetch-intake-p entry r0 r1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-issue-held-fetch-roles-match-p pc prior rx ghost))
      (and (s14-issue-selected-engine-data-p pc prior rx (acl2::tp-get :txn ref))
           (s14-physical-selected-retirement-inputs-p prior rx pc i j k ell pos
             (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))))
  :hints (("Goal"
    :use (s14-v2-reached-age-two-issue-has-the-original-reference-site
          s14-v2-reached-age-two-issue-supplies-the-selected-engine-guards
          s14-v2-prefix-has-the-known-retained-b-operand-at-issue
          (:instance s14-v2-issue-reference-types-the-fitted-coordinate
            (history (caddr (cddddr (cddddr prefix))))
            (ref (car (cddddr prefix))) (rom (acl2::stories260k-fixed-rom))
            (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (i (nth 4 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (j (nth 5 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (k (nth 6 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (ell (nth 7 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (pos (nth 8 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (limit (nth 9 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix)))))))
          (:instance s14-v2-every-valid-pc-has-a-certified-issue-engine
            (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix)))))))
          (:instance s14-v2-ordered-age-two-intake-supplies-the-physical-ready-tests
            (entry (caar (cddddr (cddddr prefix))))
            (r0 (car (cddddr (car (cddddr (cddddr prefix))))))
            (r1 (cadr (cddddr (car (cddddr (cddddr prefix))))))
            (ghost (cadr prefix)) (ref (car (cddddr prefix)))
            (rom (acl2::stories260k-fixed-rom))
            (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (i (nth 4 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (j (nth 5 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (k (nth 6 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (ell (nth 7 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (pos (nth 8 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (limit (nth 9 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix)))))))
          (:instance s14-checked-age-two-domains-provide-both-issue-and-retirement-inputs
            (history (caddr (cddddr (cddddr prefix))))
            (entry (caar (cddddr (cddddr prefix))))
            (rx0 (car (cddddr (car (cddddr (cddddr prefix))))))
            (rx1 (cadr (cddddr (car (cddddr (cddddr prefix))))))
            (ghost (cadr prefix)) (ref (car (cddddr prefix)))
            (rom (acl2::stories260k-fixed-rom))
            (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (i (nth 4 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (j (nth 5 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (k (nth 6 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (ell (nth 7 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (pos (nth 8 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))
            (limit (nth 9 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))))
    :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-v2-selected-divider-engine-data-supplies-the-iterative-guard
   (implies (and (member-equal pc *s14-div-sites*)
                 (s14-issue-selected-engine-data-p pc prior rx txn))
     (equal (svex-eval (s14-intake-iterative-live-data-guard pc)
                      (s14-public-native-base 1 rx prior)) 1))
   :hints (("Goal"
     :in-theory (union-theories '(s14-issue-selected-engine-data-p
           s14-issue-slow-selected-data-p member-equal (:e member-equal) (:e equal)
           car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-reached-age-two-divider-issue-supplies-the-joined-intake
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior ghost & & ref & & & fetch & past) prefix)
       ((list entry & & & r0 r1) fetch)
       (view (m5d-vg-cursor-view entry))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (equal (acl2::tp-get :age ref) 2)
                  (member-equal pc *s14-div-sites*)
                  (s14-v2-prefix-retains-known-b-p powerup prefix)
                  (s14-issue-ordered-fetch-intake-p entry r0 r1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-issue-held-fetch-roles-match-p pc prior rx ghost))
      (s14-joined-selected-divider-intake-p (list 1 rx) rom prior ref past
        (list entry r0 r1))))
  :hints (("Goal"
    :use (s14-v2-reached-age-two-issue-has-the-original-reference-site
          s14-v2-reached-age-two-supplies-numeric-issue-and-retirement-inputs
          (:instance s14-v2-selected-divider-engine-data-supplies-the-iterative-guard
            (prior (car prefix)) (txn (acl2::tp-get :txn (car (cddddr prefix))))
            (pc (nth 2 (m5d-vg-cursor-view (caar (cddddr (cddddr prefix))))))))
    :in-theory (union-theories '(s14-joined-selected-divider-intake-p
          s14-issue-reference-at-reached-site-p s14-issue-ordered-fetch-intake-p
          nth (:e nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
