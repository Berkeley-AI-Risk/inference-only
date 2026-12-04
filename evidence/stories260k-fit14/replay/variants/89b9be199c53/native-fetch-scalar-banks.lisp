; A selected scalar row serves each occurrence of its original argument.
(in-package "SV")

(include-book "native-fetch-reached-scalars" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-selected-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-shared-arguments" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-native-scalar-lane-is-the-bank-catalog-entry
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
     (and (equal (car (s14-scalar-native-lane bank)) bank)
          (not (equal bank :rom))
          (member-equal bank *s14-effect-banks*)
          (member-equal (s14-scalar-native-lane bank) acl2::*s14-native-event-lanes*)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scalar-native-lane s14-native-strobe-catalog
           assoc-equal member-equal (:e car) (:e cdr) (:e equal) (:e consp) (:e endp)
           car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-a-singleton-scalar-reference-is-its-own-key
   (implies (and (equal arg (list bank)) (not (equal bank :rom)))
     (equal (acl2::tp-address arg env) (list bank)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-address acl2::tp-indices (:e consp)
           (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-scalar-observations-supply-the-shared-source-positions
   (b* ((rom (acl2::stories260k-fixed-rom))
        (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
        (age (nfix (acl2::tp-get :age ref)))
        (lane (s14-scalar-native-lane bank))
        (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
        (key (list bank))
        (word (acl2::tp-read key (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
     (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                   (s14-fetch-qualified-observer-phase-p prior rx ref)
                   (s14-fetch-reference-cursor-aligned-p prior ref)
                   (equal key (car (s14-fetch-operands-of-bank bank (cddr (nth pc *s14-pc-insns*)))))
                   (equal (s14-probe-bit (nth 2 lane) pre) 1)
                   (equal (s14-lane-address lane nil pre) key)
                   (equal (s14-lane-word lane nil post) word))
       (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
         (s14-fetch-observer-table-rows pc age prior rx))))
   :hints (("Goal"
     :use (s14-native-scalar-lane-is-the-bank-catalog-entry
           s14-fitted-ordinary-bank-positions-share-the-template-reference-value
           (:instance s14-a-singleton-scalar-reference-is-its-own-key
             (arg (car (s14-fetch-operands-of-bank bank
                         (cddr (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-pc-insns*)))))
             (env (s14-entry-locals (nth 4 (m5d-vg-cursor-view prior))
                    (nth 5 (m5d-vg-cursor-view prior)) (nth 6 (m5d-vg-cursor-view prior))
                    (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior)))))
           (:instance s14-fitted-active-lane-supplies-all-shared-argument-positions
             (lane (s14-scalar-native-lane bank))))
     :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-selected-entry-decoded-op
           (:e consp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-scalar-row-supplies-every-position-of-the-fitted-bank
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)) (marks (cadddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
       (lane (s14-scalar-native-lane bank)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (s14-scalar-literal-clock-history-inputs-p bank history 1 rom initial nil (acl2::tp-reset))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (assoc-equal (list bank) (cadr (acl2::m5d-inflight rom ref)))
                  (acl2::s14-word-defined (list bank) marks)
                  (equal (list bank) (car (s14-fetch-operands-of-bank bank (cddr (nth pc *s14-pc-insns*)))))
                  (equal (car (s14-scalar-clock-word bank prior 1 rx)) 1)
                  (equal (s14-probe-bit (nth 2 lane) (s14-public-native-pre prior 1 rx)) 1))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :use (s14-fitted-selected-scalar-row-uses-the-initialized-original-cell
          (:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank :x) (probe 0))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
            (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-scalar-observations-supply-the-shared-source-positions
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
          (:e assoc-equal) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
