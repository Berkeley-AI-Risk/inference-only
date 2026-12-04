; Locate the rising EXP request in the literal service history. Its
; selected data comes from the age-zero capture of the same instruction.
(in-package "SV")

(include-book "native-exp-request-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-parked-numerical" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-exp-clock-compares-the-real-value-bit
  (equal (svex-eval (m5d-vg-test '=== a b) env)
         (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
  :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                                     svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-exp-clock-and-of-two-bits
  (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
   (equal (svex-eval (svex-call 'bitand (list a b)) env)
          (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))

(local
 (defthmd s14-exp-clock-request-samples-six-explicit-conditions
  (b* ((cursor (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
   (equal (svex-eval (s14-exp-native-next-request) env)
    (if (and (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env) 1)
             (equal (svex-eval (m5d-vg-contact "chip/service/n216_7") env) 1)
             (equal (svex-eval (car cursor) env) 1)
             (equal (svex-eval (cadr cursor) env) 0)
             (equal (svex-eval (nth 3 cursor) env) 1)
             (equal (svex-eval (car (m5d-vg-decoder)) env) 2))
       1 0)))
  :hints (("Goal"
    :in-theory (union-theories '(s14-exp-native-next-request m5d-vg-all
          s14-exp-clock-compares-the-real-value-bit s14-exp-clock-and-of-two-bits
          bitp svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
          (:e endp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-request-reset-is-the-current-pin
   (implies (bitp rst)
     (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                       (s14-public-native-base rst rx prior)) rst))
   :hints (("Goal" :in-theory (e/d (bitp svex-eval svexlist-eval svex-apply
                s14-public-limit-term s14-public-native-base s14-public-base-env svex-env-lookup)
               (s14-machine-tables (:e s14-machine-tables)))))))

(local
 (defthmd s14-exp-request-permit-is-the-current-fitted-permit
   (equal (svex-eval (m5d-vg-contact "chip/service/n216_7")
                    (s14-public-native-base rst rx prior))
          (s14-public-real-permit prior rst rx))
   :hints (("Goal"
     :use ((:instance m5d-vg-probe-is-the-real-low-half-clock-contact (name "chip/service/n216_7")))
     :in-theory (union-theories '(s14-public-real-permit s14-public-native-pre
                 s14-native-observed-rise acl2::mv-nth (:e mv-nth) (:e zp)
                 (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) car-cons cdr-cons)
              (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-an-actual-exp-request-can-only-sample-a-released-unparked-age-one-clock
  (let ((view (m5d-vg-cursor-view prior)) (env (s14-public-native-base rst rx prior)))
   (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                 (s14-native-non-exp-cursor-status-state-known prior)
                 (equal (svex-eval (s14-exp-native-next-request) env) 1))
     (and (not (s14-parked-cursor-edge-p prior rst rx))
          (equal (car view) 1) (equal (cadr view) 0) (equal (nth 3 view) 1))))
  :hints (("Goal"
    :use ((:instance s14-exp-clock-request-samples-six-explicit-conditions
             (env (s14-public-native-base rst rx prior)))
          s14-exp-request-reset-is-the-current-pin s14-exp-request-permit-is-the-current-fitted-permit
          s14-current-busy-fault-and-age-terms-read-the-delay-registers
          s14-the-physical-cursor-is-parked-exactly-on-reset-clear-or-idle)
    :in-theory (union-theories '((:e equal) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-from-alignment-each-actual-exp-request-belongs-to-the-original-age-one-lookup
  (let* ((rst (car pins)) (rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (env (s14-public-native-base rst rx prior)))
    (implies (and (bitp rst) (bitp rx) (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (equal (svex-eval (s14-exp-native-next-request) env) 1))
      (and (equal (acl2::m5ds-phase pins ref) :run)
           (equal (acl2::tp-get :age ref) 1)
           (equal (acl2::m5d-clock-source-op (nth 2 view) (nth 7 view) (nth 8 view)) :lut))))
  :hints (("Goal"
    :use ((:instance s14-an-actual-exp-request-can-only-sample-a-released-unparked-age-one-clock
              (rst (car pins)) (rx (cadr pins)))
          s14-aligned-nonrunning-original-service-picks-the-physical-parked-transition
          s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-the-raised-exp-request-is-exactly-the-original-age-one-live-exp-clock
              (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
           acl2::m5d-live-coordinate-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
