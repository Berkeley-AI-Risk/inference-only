(in-package "SV")
(include-book "native-exp-response-route-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-exp-prior-keys-unshadowed (key)
 (and (svar-p key) (not (equal key "service_rst_n")) (not (equal key "uart_rx_d"))
      (not (svex-env-boundp key (cadddr (s14-machine-tables))))))

(local
 (defthmd s14-exp-base-pin-pair-lookup
  (equal (svex-env-lookup key (cons (cons pin val) rest))
         (if (equal (svar-fix key) pin) (4vec-fix val)
             (svex-env-lookup key rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-exp-delay-key-in-next-base-keeps-its-prior-value
  (implies (s14-exp-prior-keys-unshadowed key)
   (equal (svex-env-lookup key (s14-public-native-base rst rx prior))
          (svex-env-lookup key prior)))
  :hints (("Goal" :in-theory (e/d (s14-exp-prior-keys-unshadowed s14-public-native-base s14-public-base-env
                     s14-exp-base-pin-pair-lookup svex-env-lookup-of-append)
                  (svex-env-lookup s14-machine-tables (:e s14-machine-tables)))))))

(local
 (defthmd s14-all-eight-rom-latch-keys-avoid-pins-and-parameters
  (implies (and (natp lane) (< lane 8))
     (s14-exp-prior-keys-unshadowed
       (s14-public-register-key (s14-fitted-exp-lane-path lane "bp_reg_sync"))))
  :hints (("Goal"
    :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
            (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :in-theory (union-theories '(natp (:e s14-exp-prior-keys-unshadowed)
                   (:e s14-fitted-exp-lane-path) (:e s14-public-register-key))
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reading-the-eight-old-registered-lanes-is-independent-of-the-next-pins
   (implies (and (natp lane) (natp n) (<= (+ lane n) 8))
    (equal (s14-exp-native-observed-lane-values lane n (s14-public-native-base rst rx prior))
           (s14-exp-native-observed-lane-values lane n prior)))
   :hints (("Goal" :induct (s14-exp-native-observed-lane-values lane n prior)
    :in-theory (e/d (s14-exp-native-observed-lane-values
                     s14-exp-native-lane-registered-word
                     s14-all-eight-rom-latch-keys-avoid-pins-and-parameters
                     s14-exp-delay-key-in-next-base-keeps-its-prior-value)
                 (s14-machine-tables (:e s14-machine-tables) s14-fitted-exp-lane-path
                  s14-public-register-key s14-public-native-base 4vec-concat (tau-system)))))))

(defthmd s14-real-exp-response-word-is-identical-with-either-following-pin
  (let ((word (m5d-vg-pack (m5d-vg-exp-contacts 31))))
    (equal (svex-eval word (s14-public-native-base rst rx prior))
           (svex-eval word prior)))
  :hints (("Goal"
   :use ((:instance s14-real-exp-word-is-the-31-bit-pack-of-the-eight-native-registers (high (s14-public-native-base rst rx prior)))
         (:instance s14-real-exp-word-is-the-31-bit-pack-of-the-eight-native-registers (high prior))
         (:instance s14-reading-the-eight-old-registered-lanes-is-independent-of-the-next-pins (lane 0) (n 8)))
   :in-theory (union-theories '((:e natp) (:e binary-+) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-exp-flag-projection-agrees-in-both-register-environments
  (implies (and (equal (caddr row) 1)
                (s14-exp-prior-keys-unshadowed (s14-public-register-key (cadr row))))
    (equal (svex-eval (s14-public-previous-term row) (s14-public-native-base rst rx prior))
           (svex-eval (s14-public-previous-term row) prior)))
  :hints (("Goal"
     :in-theory (e/d (s14-public-previous-term s14-public-limit-term
                       svex-eval svexlist-eval svex-apply
                       s14-exp-delay-key-in-next-base-keeps-its-prior-value)
                     (s14-public-native-base s14-exp-prior-keys-unshadowed 4vec-concat))))))

(defthmd s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin
  (implies (member-equal field '("exp_valid" "exp_range" "endpoint_select_q"))
    (equal (svex-eval (m5d-vg-status-bit field) (s14-public-native-base rst rx prior))
           (svex-eval (m5d-vg-status-bit field) prior)))
  :hints (("Goal"
   :use ((:instance s14-exp-flag-projection-agrees-in-both-register-environments
                  (row (list nil (cons "core" field) 1))))
   :cases ((equal field "exp_valid") (equal field "exp_range") (equal field "endpoint_select_q"))
   :in-theory (union-theories '(m5d-vg-status-bit member-equal (:e s14-public-register-key)
                       (:e s14-exp-prior-keys-unshadowed) (:e car) (:e cdr) car-cons cdr-cons)
                     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
