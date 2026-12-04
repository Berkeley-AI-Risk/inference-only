; Select the FETCH, ISSUE, and STORE obligations of one actual running clock.
(in-package "SV")

(include-book "native-joint-v2-issue-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-issue-health" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-winner-service" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-v2-running-provider-data-p (rx rom prefix)
  (b* (((list prior ghost & & ref marks & & fetch & past) prefix)
       (pins (list 1 rx)) (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref)))
       (base (s14-public-native-base 1 rx prior))
       (pre (s14-public-native-pre prior 1 rx))
       (txn (s14-scratch-original-txn rom ref))
       (intake (list (car fetch) (car (cddddr fetch)) (cadr (cddddr fetch)))))
    (and (s14-winner-service-result-cut-p pins rom prior ref)
         (implies (and (equal age 0) (equal (caar (acl2::s14-cold-current-decode ref)) :lut))
           (s14-native-defined-scalar-agrees :a marks prior
             (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))
         (implies (or (equal age 0) (equal age 1))
           (and (s14-checked-fetch-sample-p prior rx ref)
                (s14-fetch-selected-field-known-p pc age base)
                (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref)))
         (implies (equal age 2)
           (and (s14-joined-selected-divider-intake-p pins rom prior ref past intake)
                (s14-original-final-winner-issue-data-p pins rom prior ref)
                (s14-effect-history-issue-ready prior rx ghost ref)))
         (implies (or (equal age 7) (equal age 127))
           (if (s14-m1-active-completion-p ref rom)
               (equal (s14-retire-best-write-value pre) (s14-m1-final-best ref))
             (implies (s14-m1-slot-final-p ref rom)
               (s14-effect-history-store-ready prior rx ref))))
         (implies (or (m5d-rkv-store-event pc age)
                      (and (not (s14-event-cursor-can-complete view))
                           (s14-scratch-original-write-clock rom ref)
                           (assoc-eq (car (nth 2 txn)) acl2::*s14-scratch-layout*)))
           (equal (s14-native-store-result-projection 64 pre) (loghead 64 (nth 3 txn)))))))

(defthmd s14-v2-running-clock-satisfies-the-common-data-from-its-phase-providers
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & & & &) prefix)
       (pins (list 1 rx)))
    (implies (and (bitp rx) (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-v2-running-provider-data-p rx rom prefix))
      (s14-v2-prefix-selected-clock-data-p pins rom prefix)))
  :hints (("Goal"
    :use ((:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (bank :x) (pins (list 1 rx)))
          (:instance s14-aligned-running-service-clock-derives-the-joined-winner-mask
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-a-live-divider-request-is-at-the-original-age-two-cursor
             (prior (car prefix)) (rst 1))
          (:instance s14-terminal-window-rank-identifies-the-exact-cursor
             (view (m5d-vg-cursor-view (car prefix))) (rank 0)))
    :in-theory (union-theories '(s14-v2-prefix-selected-clock-data-p s14-v2-running-provider-data-p
          s14-joined-arithmetic-selected-data-p s14-joined-exp-selected-fetch-p
          s14-joined-selected-divider-intake-p s14-original-final-winner-issue-data-p
          s14-aligned-v2-payloads-except-established-retirement-p s14-aligned-v2-phase-payloads-p
          acl2::m5d-live-coordinate-p s14-fetch-reference-cursor-aligned-p s14-terminal-window-age
          nfix natp member-equal (:e nfix) (:e natp) (:e equal) (:e bitp) (:e binary-+) (:e <)
          (:e nth) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
