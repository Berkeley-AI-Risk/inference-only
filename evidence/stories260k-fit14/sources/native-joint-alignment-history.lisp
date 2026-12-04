(in-package "SV")
(include-book "native-joint-busy-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-tape-count" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-control-reset-entry" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-control-typed-next" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-joint-public-and-storage-alignment (rom prior phase ref)
  (and (s14-joint-service-agrees rom prior phase ref)
       (s14-native-legal-control-statep prior)
       (s14-fitted-old-busy-and-length-match prior ref)
       (s14-logical-tape-counts-agree prior ref)))

(defund s14-service-numerical-clock-inputs (pins rom prior ref)
  (let ((rst (car pins)) (rx (cadr pins)))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (implies (equal rst 1)
           (and (s14-core-control-words-known (s14-public-native-high prior rst rx))
                (m5ds-terminal-winner-input pins rom prior ref)
                (case (acl2::m5ds-phase pins ref)
                  (:run (m5ds-running-storage-and-health rom prior ref rx))
                  (:launch (equal (nth 1 (m5d-vg-cursor-view prior)) 0))
                  (otherwise t)))))))

(defthmd s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
  (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-service-numerical-clock-inputs pins rom prior ref))
    (s14-joint-service-sample-ready pins rom prior ref))
  :hints (("Goal"
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
         s14-service-numerical-clock-inputs s14-joint-service-sample-ready
         s14-logical-tape-counts-agree m5ds-old-public-cache-agreement s14-fitted-public-mode
         nth (:e nth) (:e zp) (:e binary-+) (:e equal) (:e car) (:e cdr)
         car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
  (let* ((rst (car pins)) (rx (cadr pins))
         (next (s14-public-native-high prior rst rx))
         (next-phase (s14-routed-uart-phase-next prior phase rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-service-numerical-clock-inputs pins rom prior ref))
      (s14-joint-public-and-storage-alignment rom next next-phase next-ref)))
  :hints (("Goal"
    :cases ((equal (car pins) 0))
    :use (s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
          s14-the-actual-clock-preserves-uart-cursor-cache-and-tape-together
          s14-joint-clock-keeps-the-source-logical-tape-and-cache-counts
          s14-joint-clock-preserves-the-physical-busy-owner-alignment
          (:instance s14-native-legal-control-state-holds-after-each-later-reset
             (rx (cadr pins)))
          (:instance s14-native-legal-control-state-preserved-with-known-core-successor
             (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-service-numerical-clock-inputs
         s14-fitted-old-busy-and-length-match s14-logical-tape-counts-agree
         s14-reset-state-actual s14-public-native-high s14-native-observed-rise
         bitp mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-service-numerical-history-inputs (history edge rom prior ref)
  (if (endp history) t
    (let ((pins (car history)))
      (and (s14-service-numerical-clock-inputs pins rom prior ref)
           (s14-service-numerical-history-inputs (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(local
 (defun s14-public-storage-alignment-induct (history edge rom prior phase ref)
   (if (endp history) (list prior phase ref)
     (let* ((pins (car history)) (rst (car pins)) (rx (cadr pins)))
       (s14-public-storage-alignment-induct (cdr history) (1+ edge) rom
          (s14-public-native-high prior rst rx)
          (s14-routed-uart-phase-next prior phase rst rx)
          (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-aligned-public-and-storage-history-needs-only-the-numerical-inputs
  (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-service-numerical-history-inputs history edge rom prior ref))
    (s14-joint-service-history-ready history edge rom prior ref))
  :hints (("Goal"
    :induct (s14-public-storage-alignment-induct history edge rom prior phase ref)
    :in-theory (union-theories '(s14-public-storage-alignment-induct
         (:induction s14-public-storage-alignment-induct) s14-service-numerical-history-inputs
         s14-joint-service-history-ready endp car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
            (pins (car history)))
          (:instance s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
            (pins (car history))))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-compulsory-reset-establishes-joint-public-and-storage-alignment
  (let ((next (s14-public-native-high (s14-native-cold powerup) 0 1))
        (ref (acl2::tp-reset)))
    (s14-joint-public-and-storage-alignment rom next nil ref))
  :hints (("Goal"
    :use ((:instance s14-native-legal-control-state-holds-after-the-compulsory-reset (rx 1))
          (:instance s14-routed-uart-agreement-is-established-on-every-physical-reset
            (prior (s14-native-cold powerup)) (rx 1))
          (:instance m5ds-reset-defines-the-empty-cache-and-tape-for-any-cold-physical-state
            (physical (s14-public-native-high (s14-native-cold powerup) 0 1)))
          (:instance s14-physical-reset-establishes-the-original-busy-and-tape-length
            (prior (s14-native-cold powerup)) (rx 1))
          (:instance s14-physical-owner-mode-is-empty-after-qualified-reset
            (old (s14-native-cold powerup)) (rx 1)))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
         s14-logical-tape-counts-agree s14-reset-state-actual s14-public-native-high s14-native-observed-rise
         mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e car) (:e cdr) (:e bitp)
         (:e acl2::tp-get) (:e acl2::tp-reset) (:e nfix) (:e len) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
