; Bind the fitted exception operands to the real numbered ISSUE pin.
(in-package "SV")

(include-book "native-joint-v2-issue-saved-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-qualified-issue-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-ordinary-fetch-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reached-issue-exceptions" :dir :fit14-v2-issue-exceptions
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-the-saved-fetches-check-each-actual-issue-exception
  (b* ((rom (acl2::stories260k-fixed-rom)) (ref (car (cddddr prefix))))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (bitp rx) (equal (acl2::tp-get :age ref) 2)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-v2-fetch-has-the-literal-entry-prefix-p powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-v2-saved-fetch-bank-inputs-p powerup prefix))
      (s14-v2-issue-exception-contacts-p rx prefix)))
  :hints (("Goal"
    :use ((:instance s14-v2-real-age-two-sample-carries-the-qualified-original-intake
             (bank :x) (rom (acl2::stories260k-fixed-rom)))
          s14-v2-two-saved-fetches-supply-the-numbered-exception-inputs
          s14-v2-current-legal-control-supplies-the-issue-owner-inputs
          (:instance s14-reached-age-two-issue-discharges-the-original-exception-operand-checks
             (history (s14-v2-before-first-fetch prefix))
             (rx0 (car (cddddr (car (cddddr (cddddr prefix))))))
             (rx1 (cadr (cddddr (car (cddddr (cddddr prefix))))))
             (rx2 rx)
             (pc (nth 2 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (i (nth 4 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (j (nth 5 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (k (nth 6 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (ell (nth 7 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (pos (nth 8 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))
             (limit (nth 9 (m5d-vg-cursor-view (car (car (cddddr (cddddr prefix)))))))))
    :in-theory (union-theories '(s14-v2-issue-exception-contacts-p s14-checked-fetch-sample-p
          acl2::associativity-of-+ acl2::commutativity-of-+ acl2::fold-consts-in-+
          (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-the-two-actual-fetches-prove-ordered-and-held-issue-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior ghost & & ref & & & fetch & &) prefix)
       ((list entry & & & r0 r1) fetch)
       (view (m5d-vg-cursor-view entry))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (bitp rx) (equal (acl2::tp-get :age ref) 2)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-v2-fetch-has-the-literal-entry-prefix-p powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-v2-saved-fetch-bank-inputs-p powerup prefix)
                  (s14-v2-saved-ordinary-fetch-words-p prefix))
      (and (s14-issue-ordered-fetch-intake-p entry r0 r1 rx pc i j k ell pos limit ghost rom ref)
           (s14-issue-held-fetch-roles-match-p pc prior rx ghost))))
  :hints (("Goal"
    :use (s14-v2-the-saved-fetches-check-each-actual-issue-exception
          s14-v2-checked-fetches-and-exception-contacts-supply-literal-issue-inputs)
    :in-theory (union-theories '(s14-v2-saved-ordinary-fetch-words-p car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
