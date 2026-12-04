; At interior execution ages none of the selected data contacts can fire.
(in-package "SV")

(include-book "native-joint-v2-running-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-store-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-the-fitted-write-ages-exclude-interior-clocks
   (or (equal (car (s14-effect-store-site pc)) 7)
       (equal (car (s14-effect-store-site pc)) 127))
   :hints (("Goal" :in-theory (union-theories '(s14-effect-store-site car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-running-interior-clocks-satisfy-the-common-data-conditions
  (b* ((rom (acl2::stories260k-fixed-rom))
       (ref (car (cddddr prefix))) (pins (list 1 rx))
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (bitp rx) (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (not (member-equal age '(0 1 2 7 127))))
      (s14-v2-prefix-selected-clock-data-p pins rom prefix)))
  :hints (("Goal"
    :use (s14-v2-running-clock-satisfies-the-common-data-from-its-phase-providers
          (:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (bank :x) (pins (list 1 rx)))
          (:instance s14-aligned-original-running-clock-has-released-physical-permit
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-released-running-winner-ce-selects-only-the-two-original-age-seven-slots
             (prior (car prefix)))
          (:instance s14-the-fitted-write-ages-exclude-interior-clocks
             (pc (nth 2 (m5d-vg-cursor-view (car prefix))))))
    :in-theory (union-theories '(s14-v2-running-provider-data-p
          s14-joint-public-and-storage-alignment s14-winner-service-result-cut-p
          s14-fetch-reference-cursor-aligned-p m5d-rkv-store-event
          member-equal (:type-prescription nfix)
          (:e nth) (:e natp) (:e equal) (:e bitp) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
