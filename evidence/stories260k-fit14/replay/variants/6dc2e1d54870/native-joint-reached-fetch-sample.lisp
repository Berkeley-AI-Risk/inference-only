; Return the literal bank observation as well as the V2 payload at a reached FETCH.
(in-package "SV")

(include-book "native-fetch-reached-v2" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-a-reached-fetch-supplies-its-exact-ready-sample-for-the-later-issue
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
       (age (nfix (acl2::tp-get :age ref)))
       (pins (list 1 rx)))
    (implies (and (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                  (bitp rx) (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal age 0) (equal age 1))
                  (s14-native-cursor-status-state-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank view) winner rom prior ref)
                  (s14-reached-fetch-bank-clock-input-list-p *s14-fetch-history-banks* history powerup rx))
      (and (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior))
           (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref)
           (s14-fetch-qualified-observer-phase-p prior rx ref)
           (s14-fetch-reference-cursor-aligned-p prior ref)
           (s14-fetch-history-fitted-bank-data-p prior rx ref)
           (m5d-vg-healthy-contacts prior rx)
           (m5d-vg-uncancelled prior rx)
           (s14-joint-service-sample-ready pins rom prior ref))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
             (bank :x) (probe 0))
          s14-from-reset-all-banks-at-age-zero-and-one-supply-the-v2-fetch
          (:instance s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
             (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-aligned-original-fetch-with-a-typed-dispatch-field-qualifies-the-observer
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-the-live-fetch-clock-is-ready-before-reading-the-selected-data
             (rom (acl2::stories260k-fixed-rom)) (witness winner)
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-reached-every-selected-bank-supplies-the-literal-fetch-data
             (banks *s14-fetch-history-banks*)))
    :in-theory (union-theories '(s14-fetch-history-fitted-bank-data-p
          (:e natp) (:e assoc-equal) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
