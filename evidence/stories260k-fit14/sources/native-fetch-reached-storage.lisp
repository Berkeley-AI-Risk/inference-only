; All three storage families are observed at the same pre-clock endpoint.
(in-package "SV")

(include-book "native-joint-scratch-from-reset" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reference-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-fetch-storage-prefix (bank history powerup)
  (s14-joint-defined-scratch-prefix bank history 1 (acl2::stories260k-fixed-rom)
    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil nil))

(defthmd s14-fetch-storage-prefix-has-the-original-service-endpoint
  (equal (caddr (s14-fetch-storage-prefix bank history powerup))
         (car (acl2::m5d-reference-cache-shadows-through history 1
                (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))
  :hints (("Goal"
    :use ((:instance s14-joined-fitted-prefix-carries-the-original-state-of-the-same-pin-history
            (edge 1) (rom (acl2::stories260k-fixed-rom)) (phase nil)
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (ref (acl2::tp-reset)) (marks nil) (defined nil) (shadow nil) (dirty nil)))
    :in-theory (union-theories '(s14-fetch-storage-prefix (:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix bank history powerup))
       (prior (car old)) (phase (cadr old)) (ref (caddr old))
       (marks (cadddr old)) (defined (car (cddddr old)))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset)))
      (and (s14-joint-public-and-storage-alignment rom prior phase ref)
           (s14-original-service-cold-state-p ref marks)
           (s14-scratch-marker-implies-row-defined bank probe marks defined)
           (s14-scratch-defined-words-agree bank prior ram defined rom tape)
           (m5ds-cache-engine-invariant rom prior ref)
           (m5d-tap-valid-prefix tape prior))))
  :hints (("Goal"
    :use ((:instance s14-actual-scratch-invariant-from-reset-needs-only-the-shared-clock-and-data-conditions
           (rom (acl2::stories260k-fixed-rom))
           (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix bank history powerup))))))
    :in-theory (union-theories '(s14-fetch-storage-prefix s14-joint-defined-scratch-p
          s14-joint-public-and-storage-alignment s14-joint-service-agrees m5ds-cursor-cache-and-tape)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
