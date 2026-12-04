; Track the initialized ordinary words of the current inference through the
; literal service clock, including arbitrary reset and CLEAR interruptions.
(in-package "SV")

(include-book "native-scratch-defined-m1" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-service-tape-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil)

(defund s14-scratch-service-write-ready-p (bank pins prior rom ref)
  (and (bitp (cadr pins))
       (implies (equal (acl2::m5ds-phase pins ref) :run)
         (s14-scratch-qualified-engine-clock bank prior (cadr pins) rom
           (acl2::m5ds-serial-prepared (cadr pins) ref)))))

(defund s14-scratch-service-defined-next (bank pins rom ref defined)
  (if (equal (acl2::m5ds-phase pins ref) :run)
      (s14-scratch-defined-by-engine-clock bank defined rom
        (acl2::m5ds-serial-prepared (cadr pins) ref))
    nil))

(defthmd s14-qualified-original-service-clock-preserves-the-defined-scratch-words
  (let* ((next (s14-public-native-high prior (car pins) (cadr pins)))
         (next-ref (acl2::m5ds-next pins edge rom ref))
         (next-defined (s14-scratch-service-defined-next bank pins rom ref defined)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*)
                  (s14-scratch-service-write-ready-p bank pins prior rom ref)
                  (s14-scratch-defined-words-agree bank prior (acl2::tp-get :ram ref)
                    defined rom tape))
      (s14-scratch-defined-words-agree bank next (acl2::tp-get :ram next-ref)
        next-defined rom tape)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run))
    :use ((:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
             (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::s ref) (acl2::pins pins))
          (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
             (acl2::k :ram) (acl2::rx (cadr pins)) (acl2::s ref))
          (:instance s14-one-qualified-genuine-m1-instruction-clock-preserves-native-initialized-scratch
             (rx (cadr pins)) (s (acl2::m5ds-serial-prepared (cadr pins) ref)))
          (:instance s14-native-cold-scratch-needs-no-physical-initialization
             (physical (s14-public-native-high prior (car pins) (cadr pins)))
             (ram (acl2::tp-get :ram (acl2::m5ds-next pins edge rom ref)))))
    :in-theory (union-theories '(s14-scratch-service-write-ready-p s14-scratch-service-defined-next
         (:e member-equal) (:e equal) mv-nth (:e mv-nth))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-scratch-service-write-ready-history-p (bank history edge prior rom ref)
  (if (endp history) t
    (let ((pins (car history)))
      (and (s14-scratch-service-write-ready-p bank pins prior rom ref)
           (s14-scratch-service-write-ready-history-p bank (cdr history) (1+ edge)
             (s14-public-native-high prior (car pins) (cadr pins)) rom
             (acl2::m5ds-next pins edge rom ref))))))

(defun s14-scratch-service-prefix (bank history edge prior rom ref defined)
  (if (endp history) (list prior ref defined)
    (let ((pins (car history)))
      (s14-scratch-service-prefix bank (cdr history) (1+ edge)
        (s14-public-native-high prior (car pins) (cadr pins)) rom
        (acl2::m5ds-next pins edge rom ref)
        (s14-scratch-service-defined-next bank pins rom ref defined)))))

(defthmd s14-all-qualified-original-service-clocks-preserve-the-defined-scratch-words
  (let ((prefix (s14-scratch-service-prefix bank history edge prior rom ref defined)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*)
                  (s14-scratch-service-write-ready-history-p bank history edge prior rom ref)
                  (s14-scratch-defined-words-agree bank prior (acl2::tp-get :ram ref)
                    defined rom tape))
      (s14-scratch-defined-words-agree bank (car prefix) (acl2::tp-get :ram (cadr prefix))
        (caddr prefix) rom tape)))
  :hints (("Goal"
    :induct (s14-scratch-service-prefix bank history edge prior rom ref defined)
    :in-theory (union-theories '(s14-scratch-service-prefix s14-scratch-service-write-ready-history-p
       s14-qualified-original-service-clock-preserves-the-defined-scratch-words
       endp car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-compulsory-reset-starts-the-service-scratch-history-with-no-defined-words
  (let* ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
         (initial (acl2::tp-reset))
         (prefix (s14-scratch-service-prefix bank history 1 after rom initial nil)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*)
                  (s14-scratch-service-write-ready-history-p bank history 1 after rom initial))
      (s14-scratch-defined-words-agree bank (car prefix) (acl2::tp-get :ram (cadr prefix))
        (caddr prefix) rom tape)))
  :hints (("Goal"
    :use ((:instance s14-all-qualified-original-service-clocks-preserve-the-defined-scratch-words
             (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (ref (acl2::tp-reset)) (defined nil))
          (:instance s14-native-cold-scratch-needs-no-physical-initialization
             (physical (s14-public-native-high (s14-native-cold powerup) 0 1))
             (ram (acl2::tp-get :ram (acl2::tp-reset)))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
