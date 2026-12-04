(in-package "SV")
(include-book "native-joint-scratch-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cursor-domain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-running-joint-service-discharges-the-actual-scratch-address-domain
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (s14-joint-service-sample-ready pins rom prior ref)
                (equal (acl2::m5ds-phase pins ref) :run))
    (s14-scratch-board-address-domain prior (cadr pins)))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-joint-running-clock-supplies-original-effect-owner-and-permit
          (:instance s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
            (rx (cadr pins)))
          (:instance s14-legal-released-service-types-all-physical-scratch-address-counters
            (rx (cadr pins)))
          (:instance s14-fitted-progress-domain-supplies-the-ordinary-scratch-address-domain
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-scratch-board-address-domain s14-scratch-board-coordinate
         s14-joint-service-agrees m5ds-cursor-cache-and-tape
         m5ds-cache-engine-invariant m5d-active-state-p m5d-canonical-running
         car-cons cdr-cons (:e equal) (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-a-reached-enabled-defined-ordinary-scratch-fetch-returns-the-original-operand
  (let* ((rx (cadr pins))
         (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
         (bank (car arg)) (row (assoc-eq bank acl2::*s14-scratch-layout*))
         (addr (s14-scratch-instruction-address arg prior rx)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  row (member-equal arg (cddr (s14-scratch-board-instruction prior rx)))
                  (equal (s14-scratch-sampled-read-enable bank prior rx) 1)
                  (member-equal (s14-flat-address addr) defined)
                  (s14-scratch-defined-words-agree bank prior ram defined rom tape))
      (equal (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx))
             (loghead (cadddr row) (acl2::tp-read addr ram rom tape)))))
  :hints (("Goal"
    :use (s14-running-joint-service-discharges-the-actual-scratch-address-domain
          s14-joint-running-clock-supplies-original-effect-owner-and-permit
          (:instance s14-an-enabled-original-scratch-operand-reaches-the-fitted-fetch-register-with-its-m1-value
             (rx (cadr pins)) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-ordinary-scratch-operand-and-destination-use-the-original-physical-addresses
  (let* ((rx (cadr pins))
         (pre (s14-public-native-pre prior 1 rx))
         (ins (s14-scratch-board-instruction prior rx))
         (bank (s14-read-bank arg))
         (dst (cadr ins)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (implies (and (member-eq bank (s14-scratch-native-bank-names))
                         (member-equal arg (cddr ins)))
             (equal (s14-probe-word (s14-scratch-native-port-wires bank nil) pre)
                    (s14-flat-address (s14-scratch-instruction-address arg prior rx))))
           (implies (member-eq (car dst) (s14-scratch-native-bank-names))
             (equal (s14-probe-word (s14-scratch-native-port-wires (car dst) t) pre)
                    (s14-flat-address (s14-scratch-instruction-address dst prior rx)))))))
  :hints (("Goal"
    :use (s14-running-joint-service-discharges-the-actual-scratch-address-domain
          (:instance s14-all-m1-scratch-read-and-write-offsets-are-sampled-by-the-native-half-clock
             (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-scratch-board-address-domain s14-scratch-board-instruction
          s14-scratch-board-coordinate s14-scratch-instruction-address
          s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
