; Discharge the running STORE observer step with the retained original result.
(in-package "SV")

(include-book "native-store-literal-join" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-store-cache-join" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-cache-write-is-the-original-slot-retirement
  (let* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (m5d-rkv-store-event pc age))
      (s14-scratch-original-write-clock rom ref)))
  :hints (("Goal"
    :use ((:instance s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age
             (pins (list 1 rx))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment m5d-rkv-store-event
          (:e s14-effect-store-site) (:e car) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-the-original-final-slot-is-the-literal-write-clock
  (equal (s14-m1-slot-final-p ref rom) (s14-scratch-original-write-clock rom ref))
  :hints (("Goal"
    :in-theory (union-theories '(s14-m1-slot-final-p s14-scratch-original-write-clock
          s14-m1-effective-txn s14-scratch-original-txn) (theory 'minimal-theory)))))

(defthmd s14-v2-retained-result-and-healthy-cursor-supply-the-normal-store-record
  (b* ((rom (acl2::stories260k-fixed-rom))
       (pins (list 1 rx)) (view (m5d-vg-cursor-view prior)))
    (implies (and (equal ref (car (acl2::m5d-reference-cache-shadows-through
                                   history start-edge rom (acl2::tp-reset) nil nil)))
                  (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-m1-slot-final-p ref rom)
                  (not (s14-m1-active-completion-p ref rom))
                  (not (s14-event-cursor-can-complete view))
                  (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                  (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                         (loghead 64 (nth 3 (acl2::tp-get :txn ref)))))
      (s14-effect-history-store-ready prior rx ref)))
  :hints (("Goal"
    :use ((:instance s14-v2-the-original-final-slot-is-the-literal-write-clock (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-running-nonterminal-store-state-requires-no-extra-cache-or-terminal-input
             (rom (acl2::stories260k-fixed-rom)))
          s14-reached-store-bus-supplies-the-v2-store-address-and-signed-word)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
