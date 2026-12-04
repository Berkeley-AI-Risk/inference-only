; Establish the actual ISSUE clock's known fitted fields before observing it.
(in-package "SV")

(include-book "native-joint-v2-running-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-store-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-v2-running-issue-is-distinct-from-each-fitted-write-age
   (not (equal (car (s14-effect-store-site pc)) 2))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-store-site car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-v2-the-actual-issue-clock-has-no-winner-write
   (b* ((rom (acl2::stories260k-fixed-rom))
        ((list prior & & & ref & & & & & &) prefix)
        (pins (list 1 rx)))
     (implies (and (bitp rx) (s14-v2-prefix-state-p :x probe rom tape prefix)
                   (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2))
       (s14-winner-service-result-cut-p pins rom prior ref)))
   :hints (("Goal"
     :use ((:instance s14-v2-running-prefix-supplies-the-original-reference-site
              (bank :x) (pins (list 1 rx)))
           (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
              (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
              (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
           (:instance s14-aligned-original-running-clock-has-released-physical-permit
              (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
              (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
           (:instance s14-released-running-winner-ce-selects-only-the-two-original-age-seven-slots
              (prior (car prefix))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
           s14-fetch-reference-cursor-aligned-p s14-winner-service-result-cut-p
           car-cons cdr-cons (:e integerp) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-original-issue-with-divider-intake-supplies-the-known-clock-words
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref marks & & fetch & past) prefix)
       (pins (list 1 rx))
       (intake (list (car fetch) (car (cddddr fetch)) (cadr (cddddr fetch)))))
    (implies (and (bitp rx) (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2)
                  (s14-joined-selected-divider-intake-p pins rom prior ref past intake))
      (and (s14-joined-arithmetic-selected-data-p pins rom prior ref marks)
           (s14-winner-service-result-cut-p pins rom prior ref)
           (s14-native-non-exp-cursor-status-state-known prior)
           (m5d-vg-healthy-contacts prior rx)
           (m5d-vg-known-words (s14-public-native-base 1 rx prior)))))
  :hints (("Goal"
    :use ((:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (bank :x) (pins (list 1 rx)))
          (:instance s14-joined-original-running-clock-supplies-the-checked-engine-health
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-aligned-running-service-clock-derives-the-joined-winner-mask
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          s14-v2-the-actual-issue-clock-has-no-winner-write
          (:instance s14-v2-running-issue-is-distinct-from-each-fitted-write-age
             (pc (nth 2 (m5d-vg-cursor-view (car prefix)))))
          (:instance s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
             (prior (car prefix)))
          (:instance s14-actual-joined-clock-discharges-arithmetic-health-and-successor-masks
             (bank :x) (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
             (marks (cadr (cddddr prefix))) (defined (caddr (cddddr prefix)))
             (past (caddr (cddddr (cddddr prefix))))
             (intake (list (car (car (cddddr (cddddr prefix))))
                           (car (cddddr (car (cddddr (cddddr prefix)))))
                           (cadr (cddddr (car (cddddr (cddddr prefix)))))))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-joined-arithmetic-selected-data-p s14-joined-exp-selected-fetch-p
          m5d-rkv-store-event nfix natp (:e equal) (:e natp) (:e nfix) (:e bitp)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
