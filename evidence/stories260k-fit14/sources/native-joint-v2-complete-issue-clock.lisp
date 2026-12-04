; Connect the clock-specific ISSUE providers to the complete prefix.
(in-package "SV")

(include-book "native-joint-v2-issue-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-issued-exception-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-issue-providers" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defun s14-v2-original-divider-catalog-agrees-below-p (n)
   (if (zp n) t
     (let ((pc (1- n)))
       (and (iff (equal (car (nth pc *s14-pc-insns*)) :div)
                 (member-equal pc *s14-div-sites*))
            (s14-v2-original-divider-catalog-agrees-below-p pc))))))

(local (assert-event (s14-v2-original-divider-catalog-agrees-below-p 104)))

(local
 (defthmd s14-v2-checked-template-membership-at-a-legal-pc
   (implies (and (natp pc) (natp n) (< pc n) (s14-v2-original-divider-catalog-agrees-below-p n)
                 (equal (car (nth pc *s14-pc-insns*)) :div))
     (member-equal pc *s14-div-sites*))
   :hints (("Goal"
     :induct (s14-v2-original-divider-catalog-agrees-below-p n)
     :in-theory (e/d (s14-v2-original-divider-catalog-agrees-below-p) (nth)))
     ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-v2-running-original-divider-is-one-of-the-seventeen-checked-sites
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase pins ref) :run)
                 (equal (caar (acl2::s14-cold-current-decode ref)) :div))
     (member-equal (nth 2 (m5d-vg-cursor-view prior)) *s14-div-sites*))
   :hints (("Goal"
     :use (s14-running-original-lookup-opcode-is-the-fitted-template-operation
           (:instance s14-v2-checked-template-membership-at-a-legal-pc
                      (pc (nth 2 (m5d-vg-cursor-view prior))) (n 104)))
     :in-theory (union-theories '((:e s14-v2-original-divider-catalog-agrees-below-p)
          (:e natp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-v2-a-request-on-the-running-issue-sample-requires-a-divider-site
   (let* ((view (m5d-vg-cursor-view prior))
          (pc (nth 2 view))
          (base (s14-public-native-base 1 rx prior)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                   (equal (svex-eval (s14-divider-live-request-edge) base) 1))
       (member-equal pc *s14-div-sites*)))
   :hints (("Goal"
     :use ((:instance s14-a-live-divider-request-is-at-the-original-age-two-cursor (rst 1))
           (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
                      (pins (list 1 rx)))
           (:instance s14-running-original-lookup-opcode-is-the-fitted-template-operation
                      (pins (list 1 rx)))
           (:instance s14-v2-running-original-divider-is-one-of-the-seventeen-checked-sites
                      (pins (list 1 rx))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment acl2::m5d-live-coordinate-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-v2-nfix-two-identifies-the-original-age
   (equal (equal (nfix age) 2) (equal age 2))
   :hints (("Goal" :in-theory (enable nfix) :do-not-induct t))))

(defthmd s14-v2-the-actual-age-two-pin-proves-the-issue-clock-providers
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & & & &) prefix)
       (pins (list 1 rx)))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (bitp rx) (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (nfix (acl2::tp-get :age ref)) 2)
                  (s14-v2-fetch-has-the-literal-entry-prefix-p powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-v2-saved-fetch-bank-inputs-p powerup prefix)
                  (s14-v2-saved-ordinary-fetch-words-p prefix)
                  (s14-v2-prefix-retains-known-b-p powerup prefix))
      (and (s14-v2-prefix-selected-clock-data-p pins rom prefix)
           (s14-v2-selected-current-issue-operands-p pins rom prefix))))
  :hints (("Goal"
    :use (s14-v2-the-two-actual-fetches-prove-ordered-and-held-issue-inputs
          (:instance s14-v2-reached-age-two-supplies-numeric-issue-and-retirement-inputs (bank :x))
          (:instance s14-v2-reached-age-two-divider-issue-supplies-the-joined-intake (bank :x))
          (:instance s14-v2-real-age-two-sample-carries-the-qualified-original-intake
             (bank :x) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (bank :x) (pins (list 1 rx)))
          (:instance s14-v2-a-request-on-the-running-issue-sample-requires-a-divider-site
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
             (rom (acl2::stories260k-fixed-rom)))
          s14-v2-running-age-two-clock-and-numeric-inputs-prove-the-issue-record)
    :in-theory (union-theories '(s14-v2-nfix-two-identifies-the-original-age
          s14-joined-selected-divider-intake-p nth (:e nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
