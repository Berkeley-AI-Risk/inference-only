(in-package "SV")

(include-book "native-ordinary-fetch-hold-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-capture" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-short-issue-history" :dir :fit14-short :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-ordinary-fetch-phase-qualifies-the-real-rx-pin
   (implies (s14-fetch-qualified-observer-phase-p prior rx ref) (bitp rx))
   :hints (("Goal" :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p)
                                               (theory 'minimal-theory))))))

(local
 (defthmd s14-ordinary-fetch-selected-first-row-reads-its-physical-source
   (b* ((row (assoc-eq bank (s14-intake-ordered-rows pc prior rx)))
        (width (s14-ordinary-source-width bank))
        (source (s14-intake-read-source bank prior rx)))
     (implies (and (s14-intake-response-bank-p bank) row
                   (s14-fetch-qualified-observer-phase-p prior rx ref)
                   (equal pc (nth 2 (m5d-vg-cursor-view prior)))
                   (unsigned-byte-p width source))
       (and (bitp rx)
            (equal (s14-intake-read-enable bank prior rx) 1)
            (equal (cadr row) (s14-scratch-lane-position bank acl2::*s14-native-event-lanes*))
            (equal (s14-intake-read-response bank (s14-public-native-high prior 1 rx)) source)
            (equal (nth 3 row) (logext width source)))))
   :hints (("Goal"
     :use (s14-ordinary-fetch-phase-qualifies-the-real-rx-pin
           s14-ordinary-fetch-ordered-row-is-the-actual-enabled-native-lane
           s14-intake-fitted-response-captures-or-holds
           s14-ordinary-fetch-known-successor-is-the-actual-fetch-observer-word)
     :in-theory (union-theories '(unsigned-byte-p integer-range-p natp
                        (:e bitp) (:e equal) nth (:e zp) (:e binary-+) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-response-width-is-positive
   (implies (s14-intake-response-bank-p bank) (posp (s14-ordinary-source-width bank)))
   :hints (("Goal" :use s14-ordinary-fetch-catalog-matches-the-physical-response-banks
                    :in-theory (theory 'minimal-theory)))))

; The remaining storage requirement describes the word in the old memory
; cell selected by the native address. All ordinary lanes report the signed
; interpretation of their fitted response register.
(defthmd s14-ordinary-fetch-row-establishes-native-capture-and-hold
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (row (assoc-eq bank (s14-intake-ordered-rows pc prior rx0)))
       (value (nth 3 row))
       (width (s14-ordinary-source-width bank))
       (source (s14-intake-read-source bank prior rx0)))
    (implies (and (s14-intake-response-bank-p bank) row
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (equal pc (nth 2 (m5d-vg-cursor-view prior)))
                  (equal pc (nth 2 (m5d-vg-cursor-view middle)))
                  (equal (nfix (acl2::tp-get :age ref0)) 0)
                  (equal (nfix (acl2::tp-get :age ref1)) 1)
                  (unsigned-byte-p width source))
      (and (s14-intake-ordinary-argument-p bank 0 prior rx0 rx1 value)
           (equal (cadr row)
                  (s14-scratch-lane-position bank acl2::*s14-native-event-lanes*))
           (not (assoc-eq bank (s14-intake-ordered-rows pc middle rx1)))
           (equal (s14-intake-read-response bank issue) source)
           (equal (s14-lane-word (s14-ordinary-fetch-lane bank) nil
                                (s14-public-native-pre issue 1 rx2))
                  value))))
  :hints (("Goal"
    :use (s14-ordinary-fetch-response-width-is-positive
          (:instance s14-ordinary-fetch-selected-first-row-reads-its-physical-source (rx rx0) (ref ref0))
          (:instance s14-ordinary-fetch-phase-qualifies-the-real-rx-pin
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (ref ref1))
          (:instance s14-ordinary-fetch-all-age-one-rows-hold-the-ordinary-registers
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (ref ref1))
          (:instance s14-intake-fitted-response-captures-or-holds
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          (:instance s14-ordinary-fetch-known-register-is-the-actual-issue-observer-word
            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
          (:instance s14-ordinary-intake-comes-from-the-actual-selected-fetch-successor
            (phase 0) (value (nth 3 (assoc-eq bank (s14-intake-ordered-rows pc prior rx0))))))
    :in-theory (union-theories '(s14-intake-age-two-state unsigned-byte-p integer-range-p
           posp natp (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-ordinary-fetch-role-descriptor-does-not-change-the-payload-value
   (implies (and (equal (s14-role-name role) bank) (s14-intake-ordinarily-signed-role-p bank))
            (equal (s14-fast-role-value role payload) (s14-fast-role-value bank payload)))
   :hints (("Goal"
     :use ((:instance s14-ordinary-fetch-catalog-matches-the-physical-response-banks))
     :in-theory (union-theories '(s14-fast-role-value s14-role-name s14-intake-ordinarily-signed-role-p
         (:e consp) member-equal (:e member-equal) (:e equal))
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-first-address-keeps-the-lane-index
   (let* ((reads0 (s14-intake-ordered-rows pc prior rx0))
          (row (assoc-equal bank reads0))
          (at-issue (assoc-equal bank (s14-intake-history-addresses pc prior rx0 rx1))))
     (implies (and bank row)
       (and at-issue (equal (cadr at-issue) (cadr row)))))
   :hints (("Goal"
     :use ((:instance s14-short-issue-keep-address-from-the-earliest-read
              (reads0 (s14-intake-ordered-rows pc prior rx0))
              (reads1 (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1))))
     :in-theory (union-theories '(s14-intake-history-addresses acl2::take-under-iff
           acl2::second-of-take (:e zp) (:e nfix) (:e <) (:e equal) (:e not))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-ordinary-fetch-original-row-supplies-the-intake-contact-and-held-issue-role
  (b* ((bank (s14-role-name role))
       (middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (reads0 (s14-intake-ordered-rows pc prior rx0))
       (row (assoc-eq bank reads0))
       (width (s14-ordinary-source-width bank))
       (value (cadr arg)))
    (implies (and (s14-intake-ordinarily-signed-role-p bank)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (equal pc (nth 2 (m5d-vg-cursor-view prior)))
                  (equal pc (nth 2 (m5d-vg-cursor-view middle)))
                  (equal (nfix (acl2::tp-get :age ref0)) 0)
                  (equal (nfix (acl2::tp-get :age ref1)) 1)
                  row
                  (s14-fetch-history-bank-provider-p bank (list (cons bank arg)) reads0)
                  (unsigned-byte-p width (s14-intake-read-source bank prior rx0)))
      (and row
           (equal (nth 2 row) (car arg))
           (equal (nth 3 row) value)
           (s14-intake-ordinary-argument-p bank (if row 0 1) prior rx0 rx1 value)
           (s14-short-issue-held-source-p role (s14-intake-history-addresses pc prior rx0 rx1)
              (s14-public-native-pre issue 1 rx2)
              (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))))
  :hints (("Goal"
    :use ((:instance s14-ordinary-fetch-catalog-matches-the-physical-response-banks (bank (s14-role-name role)))
          (:instance s14-ordinary-fetch-row-establishes-native-capture-and-hold (bank (s14-role-name role)))
          (:instance s14-intake-ordinary-argument-arrives-at-the-age-two-payload
            (bank (s14-role-name role)) (phase 0) (value (cadr arg)))
          (:instance s14-ordinary-fetch-role-descriptor-does-not-change-the-payload-value
            (bank (s14-role-name role))
            (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1)))))
          (:instance s14-ordinary-fetch-first-address-keeps-the-lane-index
            (bank (s14-role-name role))))
    :in-theory (union-theories '(s14-fetch-history-bank-provider-p s14-fetch-history-bank-arguments
          s14-fetch-history-row-matches-arguments
          s14-short-issue-held-source-p
          car-cons cdr-cons (:e nfix)
          (:e <) (:e equal) s14-intake-ordinarily-signed-role-p (:e member-equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-ordinary-fetch-known-source-cells-p (roles prior rx)
  (if (endp roles) t
    (let ((bank (s14-role-name (car roles))))
      (and (implies (s14-intake-ordinarily-signed-role-p bank)
                    (unsigned-byte-p (s14-ordinary-source-width bank)
                                     (s14-intake-read-source bank prior rx)))
           (s14-ordinary-fetch-known-source-cells-p (cdr roles) prior rx)))))

; Project both lists together so an exceptional role receives its original
; argument position, even when an instruction uses a bank more than once.
(defun s14-ordinary-fetch-exception-positions (roles args)
  (if (endp roles) nil
    (let ((rest (s14-ordinary-fetch-exception-positions (cdr roles) (cdr args))))
      (if (s14-intake-ordinarily-signed-role-p (s14-role-name (car roles)))
          rest
        (cons (cons (car roles) (car args)) rest)))))

(defthmd s14-ordinary-fetch-provides-the-intake-and-observed-issue-roles
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (reads0 (s14-intake-ordered-rows pc prior rx0))
       (reads1 (s14-intake-ordered-rows pc middle rx1))
       (addresses (s14-intake-history-addresses pc prior rx0 rx1))
       (pre (s14-public-native-pre issue 1 rx2))
       (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue)))
       (exceptions (s14-ordinary-fetch-exception-positions roles args)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (equal pc (nth 2 (m5d-vg-cursor-view prior)))
                  (equal pc (nth 2 (m5d-vg-cursor-view middle)))
                  (equal (nfix (acl2::tp-get :age ref0)) 0)
                  (equal (nfix (acl2::tp-get :age ref1)) 1)
                  (s14-fetch-history-roles-have-read-or-immediate-p roles reads0 reads1)
                  (s14-fetch-history-bank-providers-p *s14-effect-banks*
                    (s14-fetch-history-positions roles args) reads0)
                  (s14-ordinary-fetch-known-source-cells-p roles prior rx0)
                  (s14-fetch-history-intake-contacts-p (strip-cars exceptions) (strip-cdrs exceptions)
                                                       reads0 prior rx0 rx1 rx2)
                  (s14-short-issue-held-sources-p (strip-cars exceptions) addresses pre payload))
      (and (s14-fetch-history-intake-contacts-p roles args reads0 prior rx0 rx1 rx2)
           (s14-short-issue-held-sources-p roles addresses pre payload))))
  :hints (("Goal" :induct (s14-fetch-history-positions roles args)
    :in-theory (union-theories '(s14-fetch-history-positions (:induction s14-fetch-history-positions)
       s14-ordinary-fetch-exception-positions s14-ordinary-fetch-known-source-cells-p
       s14-fetch-history-roles-have-read-or-immediate-p s14-fetch-history-intake-contacts-p
       s14-short-issue-held-sources-p strip-cars strip-cdrs endp
       (:e endp) (:e equal) car-cons cdr-cons acons)
      (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-ordinary-fetch-original-row-supplies-the-intake-contact-and-held-issue-role
            (role (car roles)) (arg (car args)))
          (:instance s14-ordinary-fetch-all-age-one-rows-hold-the-ordinary-registers
            (bank (s14-role-name (car roles))) (prior (s14-public-native-high prior 1 rx0))
            (rx rx1) (ref ref1))
          (:instance s14-ordinary-fetch-catalog-matches-the-physical-response-banks
            (bank (s14-role-name (car roles))))
          (:instance s14-fetch-history-bank-providers-drop-the-first-position
            (banks *s14-effect-banks*) (position (cons (s14-role-name (car roles)) (car args)))
            (positions (s14-fetch-history-positions (cdr roles) (cdr args)))
            (rows (s14-intake-ordered-rows pc prior rx0)))
          (:instance s14-fetch-history-provider-lookup
            (banks *s14-effect-banks*) (bank (s14-role-name (car roles)))
            (positions (s14-fetch-history-positions roles args))
            (rows (s14-intake-ordered-rows pc prior rx0)))
          (:instance s14-fetch-history-head-position-matches-its-bank-provider
            (bank (s14-role-name (car roles))) (arg (car args))
            (positions (s14-fetch-history-positions (cdr roles) (cdr args)))
            (rows (s14-intake-ordered-rows pc prior rx0))))
    :in-theory (union-theories '(s14-intake-ordinarily-signed-role-p
       s14-fetch-history-bank-provider-p s14-fetch-history-bank-arguments s14-fetch-history-row-matches-arguments
       s14-fetch-history-positions s14-ordinary-fetch-exception-positions s14-ordinary-fetch-known-source-cells-p
       s14-fetch-history-roles-have-read-or-immediate-p s14-fetch-history-intake-contacts-p
       s14-short-issue-held-sources-p strip-cars strip-cdrs endp
       (:e endp) (:e equal) (:e member-equal) car-cons cdr-cons acons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
