; Recover the original M1 key from the fitted observer's physical address pins.
(in-package "SV")

(include-book "native-joint-scratch-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthmd s14-ordinary-scratch-probe-address-decodes-the-logical-row
   (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp row))
     (equal (s14-probe-address bank row) (s14-scratch-m1-key bank row)))
   :hints (("Goal"
     :use ((:instance bitops::floor-to-logtail (bitops::i row) (bitops::n 7))
           (:instance bitops::mod-to-loghead (bitops::i row) (bitops::n 7)))
     :in-theory (union-theories
       '(s14-probe-address s14-scratch-m1-key s14-scratch-two-index-bankp
         assoc-equal member-equal natp car-cons cdr-cons
         (:e ash) (:e car) (:e cdr) (:e consp) (:e equal) (:e <))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-scratch-observer-lane-address-uses-the-raw-row
   (let ((row (s14-probe-word (s14-scratch-native-port-wires bank writep) pre)))
     (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp row))
       (equal (s14-lane-address (s14-native-scratch-row bank) writep pre)
              (s14-probe-address bank row))))
   :hints (("Goal"
     :in-theory (union-theories
       '(s14-lane-address s14-native-scratch-row s14-native-strobe-catalog
         s14-scratch-native-port-wires assoc-equal nth car-cons cdr-cons
         acl2::commutativity-of-+ acl2::unicity-of-0 natp fix
         (:e nfix) (:e car) (:e cdr) (:e consp) (:e equal) (:e nth))
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-original-ordinary-scratch-key-fixes-the-observer-address
   (implies (and (s14-scratch-address-keyp key)
                 (equal (s14-probe-word (s14-scratch-native-port-wires (car key) writep) pre)
                        (s14-flat-address key)))
     (equal (s14-lane-address (s14-native-scratch-row (car key)) writep pre) key))
   :hints (("Goal"
     :use ((:instance s14-ordinary-scratch-observer-lane-address-uses-the-raw-row (bank (car key)))
           (:instance s14-ordinary-scratch-probe-address-decodes-the-logical-row
             (bank (car key)) (row (s14-flat-address key))))
     :in-theory (union-theories '(s14-scratch-address-keyp s14-scratch-logical-rowp)
                      (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-scratch-argument-and-key-use-the-same-bank
   (implies (assoc-eq (car arg) acl2::*s14-scratch-layout*)
     (and (member-eq (car arg) (s14-scratch-native-bank-names))
          (equal (s14-read-bank arg) (car arg))
          (equal (car (s14-scratch-instruction-address arg prior rx)) (car arg))))
   :hints (("Goal"
     :in-theory (union-theories
       '(s14-scratch-native-bank-names s14-scratch-instruction-address
         acl2::tp-address s14-read-bank assoc-equal member-equal car-cons cdr-cons
         (:e car) (:e cdr) (:e consp) (:e equal) (:e strip-cars))
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-running-ordinary-scratch-observer-address-is-the-original-m1-key
  (let* ((rx (cadr pins))
         (pre (s14-public-native-pre prior 1 rx))
         (ins (s14-scratch-board-instruction prior rx))
         (bank (car arg))
         (key (s14-scratch-instruction-address arg prior rx)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (assoc-eq bank acl2::*s14-scratch-layout*)
                  (if writep (equal arg (cadr ins)) (member-equal arg (cddr ins))))
      (equal (s14-lane-address (s14-native-scratch-row bank) writep pre) key)))
  :hints (("Goal"
    :cases (writep)
    :use (s14-running-joint-service-discharges-the-actual-scratch-address-domain
          s14-reached-ordinary-scratch-operand-and-destination-use-the-original-physical-addresses
          (:instance s14-every-ordinary-live-board-operand-has-its-original-m1-key (rx (cadr pins)))
          (:instance s14-ordinary-scratch-argument-and-key-use-the-same-bank (rx (cadr pins)))
          (:instance s14-original-ordinary-scratch-key-fixes-the-observer-address
            (key (s14-scratch-instruction-address arg prior (cadr pins)))
            (pre (s14-public-native-pre prior 1 (cadr pins)))))
    :in-theory (union-theories '(s14-lane-address s14-scratch-native-port-wires)
                     (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
