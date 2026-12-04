; Append the current pins at the endpoint and edge of the same scalar prefix.
(in-package "SV")

(include-book "native-scalar-prefix-endpoint" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reference-append" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-reached-fetch" :dir :fit14-destination-context :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-scalar-prefix-numbered-edge-arithmetic
   (implies (natp edge)
     (and (equal (+ 0 edge) edge) (natp (1+ edge))))))

(defthmd s14-fitted-scalar-prefix-appends-at-the-numbered-edge
  (let ((reached (s14-fitted-scalar-service-prefix past edge rom prior phase ref marks)))
    (implies (natp edge)
      (equal (s14-fitted-scalar-service-prefix (append past suffix) edge rom prior phase ref marks)
             (s14-fitted-scalar-service-prefix suffix (+ edge (len past)) rom
               (car reached) (cadr reached) (caddr reached) (cadddr reached)))))
  :hints (("Goal"
    :induct (s14-fitted-scalar-service-prefix past edge rom prior phase ref marks)
    :in-theory (union-theories '(s14-fitted-scalar-service-prefix binary-append len endp
          acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+
          s14-scalar-prefix-numbered-edge-arithmetic natp acl2::fix (:t len) (:e acl2-numberp) (:e endp) (:e equal) (:e binary-+)
          car-cons cdr-cons)
       (theory 'minimal-theory)))))

(local
 (defthmd s14-one-scalar-prefix-clock-advances-the-four-literal-fields
   (equal (s14-fitted-scalar-service-prefix (list pins) edge rom prior phase ref marks)
          (list (s14-public-native-high prior (car pins) (cadr pins))
                (s14-routed-uart-phase-next prior phase (car pins) (cadr pins))
                (acl2::m5ds-next pins edge rom ref)
                (s14-original-service-cold-marks-next pins rom ref marks)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fitted-scalar-service-prefix (:e endp)
           car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-literal-scalar-clock-qualification-appends-at-its-own-endpoint
   (let ((reached (s14-fitted-scalar-service-prefix past edge rom prior phase ref marks)))
     (implies (and (natp edge)
                   (s14-scalar-literal-clock-history-inputs-p bank past edge rom prior phase ref)
                   (s14-scalar-literal-clock-history-inputs-p bank suffix (+ edge (len past)) rom
                     (car reached) (cadr reached) (caddr reached)))
       (s14-scalar-literal-clock-history-inputs-p bank (append past suffix) edge rom prior phase ref)))
   :hints (("Goal"
     :induct (s14-fitted-scalar-service-prefix past edge rom prior phase ref marks)
     :in-theory (union-theories '(s14-fitted-scalar-service-prefix s14-scalar-literal-clock-history-inputs-p
           binary-append len endp acl2::associativity-of-+ acl2::commutativity-of-+
           acl2::commutativity-2-of-+ s14-scalar-prefix-numbered-edge-arithmetic natp acl2::fix (:t len) (:e acl2-numberp)
           (:e endp) (:e equal) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-qualified-scalar-prefix-appends-the-current-literal-pins
  (let* ((start (s14-public-native-high (s14-native-cold powerup) 0 1))
         (reset (acl2::tp-reset))
         (reached (s14-fitted-scalar-service-prefix past 1 rom start nil reset nil))
         (prior (car reached))
         (phase (cadr reached))
         (ref (caddr reached))
         (marks (cadddr reached))
         (edge (+ 1 (len past)))
         (extended (append past (list pins))))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-scalar-literal-clock-history-inputs-p bank past 1 rom start nil reset)
                  (equal pins (list (car pins) (cadr pins)))
                  (bitp (car pins)) (bitp (cadr pins))
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-scalar-prefix-selected-data-p bank pins rom prior ref))
      (and (s14-scalar-literal-clock-history-inputs-p bank extended 1 rom start nil reset)
           (equal (s14-fitted-scalar-service-prefix extended 1 rom start nil reset nil)
                  (list (s14-public-native-high prior (car pins) (cadr pins))
                        (s14-routed-uart-phase-next prior phase (car pins) (cadr pins))
                        (acl2::m5ds-next pins edge rom ref)
                        (s14-original-service-cold-marks-next pins rom ref marks)))
           (equal ref (car (acl2::m5d-reference-cache-shadows-through past 1 rom reset nil nil)))
           (equal (acl2::m5ds-next pins edge rom ref)
                  (car (acl2::m5d-reference-cache-shadows-through extended 1 rom reset nil nil))))))
  :hints (("Goal"
    :use ((:instance s14-aligned-scalar-endpoint-supplies-the-exact-literal-clock
             (edge (+ 1 (len past)))
             (prior (car (s14-fitted-scalar-service-prefix past 1 rom
                           (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
             (phase (cadr (s14-fitted-scalar-service-prefix past 1 rom
                            (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
             (ref (caddr (s14-fitted-scalar-service-prefix past 1 rom
                            (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil))))
          (:instance s14-literal-scalar-clock-qualification-appends-at-its-own-endpoint
             (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil) (suffix (list pins)))
          (:instance s14-fitted-scalar-prefix-appends-at-the-numbered-edge
             (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil) (suffix (list pins)))
          (:instance s14-fitted-scalar-prefix-carries-the-original-state-of-the-same-pin-history
             (history past) (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil) (shadow nil) (dirty nil))
          (:instance acl2::m5d-reference-shadow-prefix-records-the-original-successor-on-the-next-pin
            (acl2::past past) (acl2::pins pins) (acl2::rom rom)))
    :in-theory (union-theories '(s14-one-scalar-prefix-clock-advances-the-four-literal-fields
           (:e natp) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
