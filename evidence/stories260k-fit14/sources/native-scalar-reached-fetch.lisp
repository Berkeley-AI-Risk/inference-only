; Connect a selected scalar FETCH to the signed value on the original pin history.
(in-package "SV")

(include-book "native-scalar-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-fetch-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-scalar-widths" :dir :fit14-widths :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defun s14-scalar-reference-prefix-induction
     (history edge rom prior phase ref marks shadow dirty)
   (if (endp history) (list prior phase ref marks shadow dirty)
     (let* ((pins (car history)) (rst (car pins)) (rx (cadr pins))
            (next-ref (acl2::m5ds-next pins edge rom ref))
            (next-shadow (acl2::m5d-reference-cache-ghost-next rom ref next-ref shadow dirty)))
       (s14-scalar-reference-prefix-induction (cdr history) (1+ edge) rom
         (s14-public-native-high prior rst rx)
         (s14-routed-uart-phase-next prior phase rst rx)
         next-ref (s14-original-service-cold-marks-next pins rom ref marks)
         (car next-shadow) (cadr next-shadow))))))

(defthmd s14-fitted-scalar-prefix-carries-the-original-state-of-the-same-pin-history
  (implies (natp edge)
    (equal (caddr (s14-fitted-scalar-service-prefix history edge rom prior phase ref marks))
           (car (acl2::m5d-reference-cache-shadows-through history edge rom ref shadow dirty))))
  :hints (("Goal"
    :induct (s14-scalar-reference-prefix-induction history edge rom prior phase ref marks shadow dirty)
    :in-theory (union-theories '(s14-scalar-reference-prefix-induction
          (:induction s14-scalar-reference-prefix-induction)
          s14-fitted-scalar-service-prefix acl2::m5d-reference-cache-shadows-through
          acl2::m5ds-next acl2::nfix-when-natp natp endp
          mv-nth (:e mv-nth) (:e zp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-reached-selected-scalar-fetch-returns-the-original-signed-word-and-operand
  (let* ((rom (acl2::stories260k-fixed-rom))
         (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
         (out (s14-fitted-scalar-service-prefix history 1 rom initial nil (acl2::tp-reset) nil))
         (prior (car out)) (ref (caddr out)) (marks (cadddr out))
         (tape (acl2::tp-get :tape ref)) (ram (acl2::tp-get :ram ref))
         (word (acl2::tp-read (list bank) ram rom tape))
         (lane (s14-scalar-native-lane bank)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-scalar-literal-clock-history-inputs-p bank history 1 rom initial nil (acl2::tp-reset))
                  (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (acl2::m5d-reference-cursor ref)
                         (acl2::m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit))
                  (assoc-equal (list bank) (cadr (acl2::m5d-inflight rom ref)))
                  (acl2::s14-word-defined (list bank) marks)
                  (bitp rx)
                  (equal (car (s14-scalar-clock-word bank prior 1 rx)) 1))
      (and (equal (s14-lane-address lane nil (s14-public-native-pre prior 1 rx)) (list bank))
           (equal (s14-lane-word lane nil (s14-public-native-post prior 1 rx)) word)
           (equal (s14-scalar-actual-word bank t (s14-public-native-high prior 1 rx))
                  (loghead (s14-scalar-m1-width bank) word)))))
  :hints (("Goal"
    :use ((:instance s14-fitted-scalar-prefix-carries-the-original-state-of-the-same-pin-history
            (edge 1) (rom (acl2::stories260k-fixed-rom))
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)) (marks nil) (shadow nil) (dirty nil))
          (:instance s14-every-selected-reached-original-scalar-read-fits-the-actual-observer (edge 1))
          (:instance s14-scalar-literal-prefix-agrees-from-any-modeled-powerup
            (rom (acl2::stories260k-fixed-rom))
            (tape (acl2::tp-get :tape
              (caddr (s14-fitted-scalar-service-prefix history 1 (acl2::stories260k-fixed-rom)
                (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))))
          (:instance s14-an-enabled-fitted-scalar-fetch-reports-the-original-address-and-signed-word
            (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fitted-scalar-service-prefix history 1 (acl2::stories260k-fixed-rom)
                      (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (marks (cadddr (s14-fitted-scalar-service-prefix history 1 (acl2::stories260k-fixed-rom)
                      (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (ram (acl2::tp-get :ram (car (acl2::m5d-reference-cache-shadows-through
                     history 1 (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
            (tape (acl2::tp-get :tape (car (acl2::m5d-reference-cache-shadows-through
                     history 1 (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))))
          (:instance s14-an-enabled-defined-native-scalar-fetch-copies-the-original-model-cell
            (rst 1) (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fitted-scalar-service-prefix history 1 (acl2::stories260k-fixed-rom)
                      (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (marks (cadddr (s14-fitted-scalar-service-prefix history 1 (acl2::stories260k-fixed-rom)
                      (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (ram (acl2::tp-get :ram (car (acl2::m5d-reference-cache-shadows-through
                     history 1 (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
            (tape (acl2::tp-get :tape (car (acl2::m5d-reference-cache-shadows-through
                     history 1 (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))))
    :in-theory (union-theories '(s14-scalar-literal-history-state-p (:e natp) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
