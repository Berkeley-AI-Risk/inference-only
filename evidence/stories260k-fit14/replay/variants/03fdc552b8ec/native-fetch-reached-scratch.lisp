; Decode a selected row using the source and physical definitions of the old prefix.
(in-package "SV")

(include-book "native-fetch-reached-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-initialized-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-reached-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-scratch-prefix-nth-four-is-the-defined-list
   (equal (nth 4 x) (car (cddddr x)))
   :hints (("Goal" :in-theory (enable nth)))))

(defthmd s14-fitted-selected-scratch-row-uses-the-initialized-original-cell
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (rx (cadr pins)) (bank (car arg))
       (old (s14-fetch-storage-prefix bank history powerup))
       (prior (car old)) (ref (caddr old))
       (dec (acl2::s14-cold-current-decode ref))
       (key (acl2::tp-address arg (cadr dec)))
       (probe (s14-flat-address key))
       (defined (car (cddddr old)))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
       (lane (s14-native-scratch-row bank))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (member-equal arg (cddar dec))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1))
      (and (member-equal probe defined)
           (equal (s14-effect-sample-port-locations (list (list idx lane)) nil pre post)
                  (list (list (car lane) idx key (acl2::tp-read key ram rom tape)))))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank (car arg))
            (probe (s14-flat-address (acl2::tp-address arg
                     (cadr (acl2::s14-cold-current-decode
                       (caddr (s14-fetch-storage-prefix (car arg) history powerup))))))))
          (:instance s14-current-original-ordinary-operand-has-a-defined-fitted-row
            (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fetch-storage-prefix (car arg) history powerup)))
            (phase (cadr (s14-fetch-storage-prefix (car arg) history powerup)))
            (ref (caddr (s14-fetch-storage-prefix (car arg) history powerup)))
            (marks (cadddr (s14-fetch-storage-prefix (car arg) history powerup)))
            (defined (car (cddddr (s14-fetch-storage-prefix (car arg) history powerup)))))
          (:instance s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
            (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fetch-storage-prefix (car arg) history powerup)))
            (phase (cadr (s14-fetch-storage-prefix (car arg) history powerup)))
            (ref (caddr (s14-fetch-storage-prefix (car arg) history powerup))))
          (:instance s14-aligned-scratch-address-is-the-literal-original-service-key
            (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fetch-storage-prefix (car arg) history powerup)))
            (phase (cadr (s14-fetch-storage-prefix (car arg) history powerup)))
            (ref (caddr (s14-fetch-storage-prefix (car arg) history powerup))))
          (:instance s14-joined-scratch-prefix-fetch-row-is-the-exact-original-operand
            (edge 1) (initial-phase nil)
            (initial (s14-public-native-high (s14-native-cold powerup) 0 1))))
    :in-theory (union-theories '(s14-fetch-storage-prefix s14-scratch-reached-cursor-agrees
          s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-scratch-prefix-nth-four-is-the-defined-list (:e nth) (:e natp) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
