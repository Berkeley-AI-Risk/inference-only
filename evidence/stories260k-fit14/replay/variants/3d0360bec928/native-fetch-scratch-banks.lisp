; Match each selected scratch argument to the one fitted bank row.
(in-package "SV")

(include-book "native-fetch-reached-scratch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-selected-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-shared-arguments" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fitted-scratch-address-uses-the-template-entry-locals
   (let ((view (m5d-vg-cursor-view prior)))
     (equal (s14-scratch-instruction-address arg prior rx)
            (acl2::tp-address arg (s14-entry-locals (nth 4 view) (nth 5 view) (nth 6 view)
                                                    (nth 7 view) (nth 8 view)))))
   :hints (("Goal"
     :use s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
     :in-theory (union-theories '(s14-scratch-instruction-address
           s14-scratch-logical-counter-inputs s14-entry-locals nth
           (:e nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-native-scratch-lane-is-the-bank-catalog-entry
   (implies (assoc-eq bank acl2::*s14-scratch-layout*)
     (and (equal (car (s14-native-scratch-row bank)) bank)
          (member-equal bank *s14-effect-banks*)
          (member-equal (s14-native-scratch-row bank) acl2::*s14-native-event-lanes*)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-native-scratch-row assoc-equal member-equal
           (:e car) (:e cdr) (:e equal) (:e consp) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-fitted-scratch-singleton-row-exposes-its-address-and-word
   (implies (equal (s14-effect-sample-port-locations (list (list 0 lane)) nil pre post)
                   (list (list (car lane) 0 key word)))
     (and (equal (s14-lane-address lane nil pre) key)
          (equal (s14-lane-word lane nil post) word)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-sample-port-locations endp
           (:e endp) (:e equal) car-cons cdr-cons cons-equal)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-scratch-observations-supply-the-shared-source-positions
   (b* ((rom (acl2::stories260k-fixed-rom)) (bank (car arg))
        (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
        (age (nfix (acl2::tp-get :age ref)))
        (lane (s14-native-scratch-row bank))
        (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
        (key (s14-scratch-instruction-address arg prior rx))
        (word (acl2::tp-read key (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
     (implies (and (consp arg) (assoc-eq bank acl2::*s14-scratch-layout*)
                   (s14-fetch-qualified-observer-phase-p prior rx ref)
                   (s14-fetch-reference-cursor-aligned-p prior ref)
                   (equal arg (car (s14-fetch-operands-of-bank bank (cddr (nth pc *s14-pc-insns*)))))
                   (equal (s14-probe-bit (nth 2 lane) pre) 1)
                   (equal (s14-effect-sample-port-locations (list (list 0 lane)) nil pre post)
                          (list (list (car lane) 0 key word))))
       (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
         (s14-fetch-observer-table-rows pc age prior rx))))
   :hints (("Goal"
     :use ((:instance s14-native-scratch-lane-is-the-bank-catalog-entry (bank (car arg)))
           s14-fitted-scratch-address-uses-the-template-entry-locals
           (:instance s14-fitted-ordinary-bank-positions-share-the-template-reference-value (bank (car arg)))
           (:instance s14-fitted-active-lane-supplies-all-shared-argument-positions
             (lane (s14-native-scratch-row (car arg))))
           (:instance s14-fitted-scratch-singleton-row-exposes-its-address-and-word
             (lane (s14-native-scratch-row (car arg)))
             (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
             (key (s14-scratch-instruction-address arg prior rx))
             (word (acl2::tp-read (s14-scratch-instruction-address arg prior rx)
                       (acl2::tp-get :ram ref) (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref)))))
     :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-selected-entry-decoded-op
           car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-scratch-row-supplies-every-position-of-the-fitted-bank
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (bank (car arg)) (old (s14-fetch-storage-prefix bank history powerup))
       (prior (car old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref)))
       (dec (acl2::s14-cold-current-decode ref))
       (key (acl2::tp-address arg (cadr dec)))
       (lane (s14-native-scratch-row bank)))
    (implies (and (consp arg) (assoc-eq bank acl2::*s14-scratch-layout*) (natp (s14-flat-address key))
                  (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (member-equal arg (cddar dec))
                  (equal arg (car (s14-fetch-operands-of-bank bank (cddr (nth pc *s14-pc-insns*)))))
                  (equal (s14-probe-bit (nth 2 lane) (s14-public-native-pre prior 1 rx)) 1))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :use ((:instance s14-fitted-selected-scratch-row-uses-the-initialized-original-cell
            (pins (list 1 rx)) (idx 0))
          (:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank (car arg)) (probe (s14-flat-address (acl2::tp-address arg
              (cadr (acl2::s14-cold-current-decode (caddr (s14-fetch-storage-prefix (car arg) history powerup))))))))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
            (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix (car arg) history powerup)))
            (phase (cadr (s14-fetch-storage-prefix (car arg) history powerup)))
            (ref (caddr (s14-fetch-storage-prefix (car arg) history powerup))))
          (:instance s14-aligned-scratch-address-is-the-literal-original-service-key
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix (car arg) history powerup)))
            (phase (cadr (s14-fetch-storage-prefix (car arg) history powerup)))
            (ref (caddr (s14-fetch-storage-prefix (car arg) history powerup))))
          (:instance s14-scratch-observations-supply-the-shared-source-positions
            (prior (car (s14-fetch-storage-prefix (car arg) history powerup)))
            (ref (caddr (s14-fetch-storage-prefix (car arg) history powerup)))))
    :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
