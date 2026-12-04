; The ordinary scratch and nine scalar proofs share the same old service state.
(in-package "SV")

(include-book "native-fetch-reached-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-reference-cut" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-fetch-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-scalar-widths" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-scalar-and-scratch-prefix-have-the-same-state-and-source-marks
   (b* ((s (s14-fitted-scalar-service-prefix history edge rom prior phase ref marks))
        (w (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
     (and (equal (car s) (car w))
          (equal (cadr s) (cadr w))
          (equal (caddr s) (caddr w))
          (equal (cadddr s) (cadddr w))))
   :hints (("Goal"
     :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
     :in-theory (union-theories '(s14-fitted-scalar-service-prefix
           s14-joint-defined-scratch-prefix endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-fit14-fetch-old-prefix-carries-each-defined-scalar
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix scratch-bank history powerup))
       (prior (car old)) (ref (caddr old)) (marks (cadddr old))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-scalar-literal-clock-history-inputs-p bank history 1 rom initial nil (acl2::tp-reset)))
      (s14-native-defined-scalar-agrees bank marks prior ram rom tape)))
  :hints (("Goal"
    :use ((:instance s14-scalar-and-scratch-prefix-have-the-same-state-and-source-marks
            (bank scratch-bank) (rom (acl2::stories260k-fixed-rom)) (edge 1)
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)) (marks nil) (defined nil))
          (:instance s14-scalar-literal-prefix-agrees-from-any-modeled-powerup
            (rom (acl2::stories260k-fixed-rom))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix scratch-bank history powerup))))))
    :in-theory (union-theories '(s14-fetch-storage-prefix s14-scalar-literal-history-state-p)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fitted-selected-scalar-row-uses-the-initialized-original-cell
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)) (marks (cadddr old))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
       (lane (s14-scalar-native-lane bank)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (s14-scalar-literal-clock-history-inputs-p bank history 1 rom initial nil (acl2::tp-reset))
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (assoc-equal (list bank) (cadr (acl2::m5d-inflight rom ref)))
                  (acl2::s14-word-defined (list bank) marks)
                  (equal (car (s14-scalar-clock-word bank prior 1 rx)) 1))
      (and (equal (s14-lane-address lane nil (s14-public-native-pre prior 1 rx)) (list bank))
           (equal (s14-lane-word lane nil (s14-public-native-post prior 1 rx))
                  (acl2::tp-read (list bank) ram rom tape)))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
             (bank :x) (probe 0))
          (:instance s14-fetch-storage-prefix-has-the-original-service-endpoint (bank :x))
          (:instance s14-fit14-fetch-old-prefix-carries-each-defined-scalar (scratch-bank :x))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
            (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-every-selected-reached-original-scalar-read-fits-the-actual-observer
            (edge 1)
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (age (nth 3 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (i (nth 4 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (j (nth 5 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (k (nth 6 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (ell (nth 7 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (pos (nth 8 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (limit (nth 9 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-an-enabled-fitted-scalar-fetch-reports-the-original-address-and-signed-word
            (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (marks (cadddr (s14-fetch-storage-prefix :x history powerup)))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup))))))
    :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p
          (:e assoc-equal) (:e natp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
