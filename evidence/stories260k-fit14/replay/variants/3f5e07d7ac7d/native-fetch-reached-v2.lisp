; Obtain the V2 dispatch input from the selected bank's sampled interface.
(in-package "SV")

(include-book "native-fetch-reached-all-banks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fetch-bank-list-input-bounds-each-selected-clock
   (implies (and (member-equal bank banks)
                 (s14-reached-fetch-bank-clock-input-list-p banks history powerup rx))
     (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx))
   :hints (("Goal"
     :induct (s14-reached-fetch-bank-clock-input-list-p banks history powerup rx)
     :in-theory (union-theories '(s14-reached-fetch-bank-clock-input-list-p
           member-equal endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-original-weight-source-supplies-the-dispatch-input
   (b* ((old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref (caddr old))
        (view (m5d-vg-cursor-view prior))
        (pc (nth 2 view)) (age (nth 3 view))
        (arg (car (s14-fetch-operands-of-bank :weights (cddr (nth pc *s14-pc-insns*))))))
     (implies (and (equal age (nfix (acl2::tp-get :age ref)))
                   (eq (s14-effect-fetch-bank-family pc age) :weights)
                   (s14-reached-fetch-bank-clock-inputs-p :weights history powerup rx))
       (s14-fetch-dispatch-inputs-p prior rx arg)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
           s14-fetch-dispatch-inputs-p s14-effect-fetch-bank-family
           (:e nth) (:e car) (:e equal) (:e nfix) (:e member-equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-old-exp-a-supplies-the-dispatch-input
   (b* ((rom (acl2::stories260k-fixed-rom))
        (old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref (caddr old))
        (view (m5d-vg-cursor-view prior))
        (pc (nth 2 view)) (age (nth 3 view)))
     (implies (and (s14-scratch-service-history-inputs history 1 rom
                     (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                   (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                   (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
                   (equal age (nfix (acl2::tp-get :age ref)))
                   (eq (s14-effect-fetch-bank-family pc age) :exp)
                   (s14-reached-fetch-bank-clock-inputs-p :exp history powerup rx))
       (s14-fetch-dispatch-inputs-p prior rx arg)))
   :hints (("Goal"
     :use s14-reached-age-one-exp-input-uses-the-exact-old-a-bits
     :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
           s14-fetch-dispatch-inputs-p s14-effect-fetch-bank-family
           s14-fetch-history-exp-selected-input-p
           (:e equal) (:e nfix) (:e member-equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-from-reset-all-banks-at-age-zero-and-one-supply-the-v2-fetch
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (or (equal age 0) (equal age 1))
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-reached-fetch-bank-clock-input-list-p *s14-fetch-history-banks* history powerup rx))
      (and (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior))
           (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank :x) (probe 0))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-fetch-bank-list-input-bounds-each-selected-clock
            (bank :weights) (banks *s14-fetch-history-banks*))
          (:instance s14-fetch-bank-list-input-bounds-each-selected-clock
            (bank :exp) (banks *s14-fetch-history-banks*))
          s14-original-weight-source-supplies-the-dispatch-input
          (:instance s14-old-exp-a-supplies-the-dispatch-input
            (arg (car (s14-fetch-operands-of-bank :weights
                   (cddr (nth (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))
                             *s14-pc-insns*))))))
          (:instance s14-from-reset-the-reached-age-zero-and-one-fetches-supply-v2
            (weight-arg (car (s14-fetch-operands-of-bank :weights
                          (cddr (nth (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))
                                    *s14-pc-insns*)))))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-fetch-dispatch-inputs-p (:e member-equal) (:e natp) (:e assoc-equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
