(in-package "SV")

(include-book "native-fetch-original-address-cones" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-weight-cones" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(local
 (defun s14-fetch-weight-address-wires-agree (n)
   (if (zp n) t
     (and (equal (nth 4 (s14-fetch-weight-lane (1- n)))
                 (nth 4 (s14-fetch-weight-lane 0)))
          (s14-fetch-weight-address-wires-agree (1- n))))))

(local (assert-event (s14-fetch-weight-address-wires-agree 16)))

(local
 (defthmd s14-fetch-weight-address-wire-prefix
   (implies (and (natp bank) (natp n) (< bank n)
                 (s14-fetch-weight-address-wires-agree n))
     (equal (nth 4 (s14-fetch-weight-lane bank))
            (nth 4 (s14-fetch-weight-lane 0))))
   :hints (("Goal" :induct (s14-fetch-weight-address-wires-agree n)
     :in-theory (e/d (s14-fetch-weight-address-wires-agree)
                     (s14-fetch-weight-lane (:e s14-fetch-weight-lane) nth))))))

(defthmd s14-fetch-all-weight-banks-use-the-same-fitted-low-address-wires
  (implies (and (natp bank) (< bank 16))
     (equal (nth 4 (s14-fetch-weight-lane bank))
            (nth 4 (s14-fetch-weight-lane 0))))
  :hints (("Goal" :use ((:instance s14-fetch-weight-address-wire-prefix (n 16)))
    :in-theory (union-theories '((:e s14-fetch-weight-address-wires-agree)
                 (:e natp)) (theory 'minimal-theory)))))

(defund s14-fetch-physical-weight-low-address ()
  (s14-public-limit-term 14 (s14-fetch-physical-rom-address-term :weights)))

(defund s14-fetch-weight-low-address-difference ()
  (m5d-kv-specialize
    (s14-public-bit-difference (s14-fetch-weight-address-term 0)
                               (s14-fetch-physical-weight-low-address))))

(defund s14-fetch-weight-low-address-masks ()
  (m5d-vg-masks
   (svexlist-variable-mask-alist
    (list (m5d-kv-specialize (s14-fetch-physical-weight-low-address))))))

(make-event
 (let* ((term (s14-fetch-weight-low-address-difference))
        (masks (s14-fetch-weight-low-address-masks))
        (proof (s14-public-proof-for-difference term masks)))
   (value
    `(defthmd s14-fetch-actual-low-weight-equations-agree-with-the-routed-bus
       (implies (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks))
         (equal (svex-eval (s14-fetch-weight-low-address-difference) env) 0))
       :hints (("Goal"
        :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                (term (s14-fetch-weight-low-address-difference))
                (bools (s14-fetch-weight-low-address-masks)) (proof ',proof)))
        :in-theory (union-theories '((:e s14-fetch-weight-low-address-difference)
                     (:e s14-fetch-weight-low-address-masks)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory))
        :do-not-induct t))))))

(local
 (defthmd s14-fetch-eval-natural-low-weight-address
   (implies (natp (svex-eval term env))
     (equal (svex-eval (s14-public-limit-term 14 term) env)
            (loghead 14 (svex-eval term env))))
   :hints (("Goal"
     :use ((:instance s14-fetch-low-cut-evaluates (width 14)))
     :in-theory (e/d (4vec-concat 4vec->upper 4vec->lower 4vec bitops::logapp-of-j-0)
                     (s14-public-limit-term svex-eval loghead))
     :do-not-induct t))))

(defthmd s14-fetch-enabled-weight-observer-samples-the-low-fourteen-bits-of-the-full-address
  (let* ((env (s14-public-native-base 1 rx prior))
         (full (svex-eval (s14-fetch-physical-rom-address-term :weights) env))
         (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (natp bank) (< bank 16) (natp full)
                  (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks)))
      (equal (s14-probe-word (nth 4 (s14-fetch-weight-lane bank)) pre)
             (loghead 14 full))))
  :hints (("Goal"
    :use (s14-fetch-all-weight-banks-use-the-same-fitted-low-address-wires
          (:instance s14-fetch-actual-low-weight-equations-agree-with-the-routed-bus
                     (env (s14-public-native-base 1 rx prior)))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
                     (term (s14-public-bit-difference (s14-fetch-weight-address-term 0)
                                                       (s14-fetch-physical-weight-low-address))))
          (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
                     (wires (nth 4 (s14-fetch-weight-lane 0))) (rst 1))
          (:instance s14-fetch-eval-natural-low-weight-address
                     (term (s14-fetch-physical-rom-address-term :weights))
                     (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-fetch-weight-low-address-difference
                 s14-fetch-weight-address-term s14-fetch-physical-weight-low-address
                 s14-public-bit-difference-means-unequal s14-snapshot-classify-strobes
                 (:e s14-fetch-weight-lane) (:e s14-effect-word-contacts-listed) (:e nth)
                 (:e equal) (:e natp) natp (:type-prescription acl2::loghead-type))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-rotary-observer-samples-the-complete-fitted-index
  (let* ((env (s14-public-native-base 1 rx prior))
         (raw (svex-eval (s14-fetch-physical-rom-address-term :rotary) env))
         (pre (s14-public-native-pre prior 1 rx)))
    (equal (s14-probe-word (nth 4 (s14-fetch-rotary-lane)) pre)
           (s14-snapshot-classify-strobes raw)))
  :hints (("Goal"
    :use ((:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
                       (wires (nth 4 (s14-fetch-rotary-lane))) (rst 1)))
    :in-theory (union-theories '(s14-fetch-physical-rom-address-term
                  (:e s14-fetch-physical-rom-address-wires) (:e s14-fetch-rotary-lane)
                  (:e nth) (:e s14-effect-word-contacts-listed) (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
