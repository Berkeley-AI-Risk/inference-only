; Bind the two fitted EXP rows to the physical age-two source selector.
(in-package "SV")

(include-book "native-special-fetch-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local
 (defthmd s14-special-exp-no-masks
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
     :in-theory (enable svex-env-check-boolmasks)))))

(local (value-triple (acl2::tshell-ensure)))

(defun s14-special-exp-state-word (endpointp)
  (if endpointp (s14-public-previous-term *s14-native-exp-endpoint-row*)
    (m5d-vg-pack (m5d-vg-exp-contacts 31))))

(defun s14-special-exp-issue-field (endpointp)
  (s14-arithmetic-source-word (if endpointp "endpoint" "low")))

(local
 (defun s14-special-exp-issue-contact-proof (endpointp name)
   (declare (xargs :mode :program))
   (let* ((source (s14-special-exp-issue-field endpointp))
          (state-word (s14-special-exp-state-word endpointp))
          (proof (s14-public-proof-for-difference
                    (s14-public-bit-difference source state-word) nil)))
     `(local
       (defthmd ,name
         (equal (svex-eval (s14-special-exp-issue-field ,endpointp)
                           (s14-public-native-base 1 rx prior))
                (svex-eval (s14-special-exp-state-word ,endpointp) prior))
         :hints (("Goal"
           :use ((:instance s14-public-verified-outputs-agree
                   (lhs (s14-special-exp-issue-field ,endpointp))
                   (rhs (s14-special-exp-state-word ,endpointp)) (masks nil) (proof ',proof)
                   (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-special-fetch-sampled-state-terms-ignore-new-clock-inputs
                   (term (s14-special-exp-state-word ,endpointp)) (rst 1)))
           :in-theory (union-theories '(s14-special-exp-no-masks
                 (:e s14-special-exp-issue-field) (:e s14-special-exp-state-word)
                 (:e svex-vars) (:e s14-special-fetch-state-vars-p)
                 (:e s14-public-bit-difference) (:e svar-boolmasks-p)
                 (:e s14-snapshot-verified-proof))
              (theory 'minimal-theory))
           :do-not-induct t)))))))

(make-event (value (s14-special-exp-issue-contact-proof t 's14-special-exp-issue-endpoint-contact)))
(make-event (value (s14-special-exp-issue-contact-proof nil 's14-special-exp-issue-low-contact)))

(local
 (defthmd s14-special-exp-payload-reads-just-the-selected-response
   (let ((endpoint (svex-eval (s14-arithmetic-source-word "endpoint") env))
         (low (svex-eval (s14-arithmetic-source-word "low") env))
         (payload (s14-fast-age-two-payload env)))
     (implies (and (bitp endpoint)
                   (implies (equal endpoint 0) (unsigned-byte-p 31 low)))
       (and (equal (svex-eval (s14-fast-source-ready :exp) env) 1)
            (equal (s14-fast-role-value :exp payload)
                   (if (equal endpoint 1) 121 low)))))
   :hints (("Goal"
     :cases ((equal (svex-eval (s14-arithmetic-source-word "endpoint") env) 1))
     :use ((:instance s14-special-fetch-packed-contact-preserves-the-known-width (field "endpoint"))
           (:instance s14-special-fetch-packed-contact-preserves-the-known-width (field "low")))
     :in-theory (union-theories '(s14-fast-source-ready s14-fast-role-value s14-role-name
           s14-arithmetic-bank-ready s14-arithmetic-eval-case-select s14-arithmetic-eval-case-equal
           s14-arithmetic-eval-known-word s14-reached-arithmetic-eval-integer
           s14-delivery-packed-field-layout unsigned-byte-p integer-range-p bitp
           (:e equal) (:e <) (:e expt) (:e assoc-equal) (:e endp) (:e consp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-special-exp-literal-bits-p (wires)
   (if (endp wires) t
     (and (bitp (car wires)) (s14-special-exp-literal-bits-p (cdr wires))))))

(local
 (defthmd s14-special-exp-literal-bit-ignores-the-snapshot
   (implies (bitp bit) (equal (s14-probe-bit bit snapshot) bit))
   :hints (("Goal" :in-theory (enable s14-probe-bit)))))

(local
 (defthmd s14-special-exp-literal-word-ignores-the-snapshot
   (implies (s14-special-exp-literal-bits-p wires)
     (equal (s14-probe-word wires snapshot) (s14-probe-word wires nil)))
   :hints (("Goal"
     :induct (s14-probe-word wires snapshot)
     :in-theory (union-theories '(s14-special-exp-literal-bits-p s14-probe-word
           s14-special-exp-literal-bit-ignores-the-snapshot car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-special-exp-endpoint-word-is-121-at-every-sample
   (equal (s14-lane-word (s14-fetch-exp-lane t) nil snapshot) 121)
   :hints (("Goal"
     :use ((:instance s14-special-exp-literal-word-ignores-the-snapshot
             (wires (nth 6 (s14-fetch-exp-lane t)))))
     :in-theory (union-theories '(s14-lane-word natp (:e s14-fetch-exp-lane)
           (:e s14-special-exp-literal-bits-p) (:e s14-probe-word) (:e nth)
           (:e equal) (:e natp) (:e car) (:e cdr))
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defund s14-special-exp-low-contact-miter ()
   (let ((low (s14-arithmetic-source-word "low")))
     (s14-effect-when-equal (s14-arithmetic-known-word low) 1
       (s14-public-bit-difference (s14-special-fetch-pre-word (s14-fetch-exp-lane nil)) low)
       0))))

(make-event
 (let* ((term (s14-special-exp-low-contact-miter))
        (proof (s14-public-proof-for-difference term nil)))
   (value
    `(local (defthmd s14-special-exp-low-contact-miter-vanishes
       (equal (svex-eval (s14-special-exp-low-contact-miter) env) 0)
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                 (term (s14-special-exp-low-contact-miter)) (bools nil) (proof ',proof)))
         :in-theory (union-theories '(s14-special-exp-no-masks
               (:e s14-special-exp-low-contact-miter)
               (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof))
            (theory 'minimal-theory))
         :do-not-induct t)))))))

(local
 (defthmd s14-special-exp-low-observer-is-the-packed-source-contact
   (let* ((env (s14-public-native-base 1 rx prior))
          (low (svex-eval (s14-arithmetic-source-word "low") env)))
     (implies (unsigned-byte-p 31 low)
       (equal (s14-lane-word (s14-fetch-exp-lane nil) nil (s14-public-native-pre prior 1 rx))
              low)))
   :hints (("Goal"
     :use ((:instance s14-special-exp-low-contact-miter-vanishes
             (env (s14-public-native-base 1 rx prior)))
           (:instance s14-special-fetch-pre-word-is-the-signed-or-unsigned-observer-word
             (lane (s14-fetch-exp-lane nil))))
     :in-theory (union-theories '(s14-special-exp-low-contact-miter
           s14-effect-fit-selects-on-real-four-valued-equality s14-public-bit-difference-means-unequal
           s14-arithmetic-eval-known-word s14-reached-arithmetic-eval-integer
           unsigned-byte-p integer-range-p (:e s14-fetch-exp-lane) (:e s14-effect-word-contacts-listed)
           (:e len) (:e nth) (:e equal) (:e expt) (:e <))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-selected-age-one-exp-read-supplies-the-issue-payload-and-retained-lane
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (at (s14-exp-index-of (s14-fetch-exp-operand-bits middle rx1)))
       (endpoint (equal at 4096))
       (lane (s14-fetch-exp-lane endpoint))
       (address (list :rom :exp 0 0 at))
       (word (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))
    (implies (s14-fetch-exp-qualified-request-p middle rx1)
      (and (equal (s14-lane-address lane nil (s14-public-native-pre middle 1 rx1)) address)
           (equal (s14-lane-word lane nil (s14-public-native-post middle 1 rx1)) word)
           (equal (s14-lane-word lane nil (s14-public-native-pre issue 1 rx2)) word)
           (s14-intake-special-source-p :exp 1 prior rx0 rx1 rx2 word))))
  :hints (("Goal"
    :cases ((equal (s14-exp-index-of
                     (s14-fetch-exp-operand-bits (s14-public-native-high prior 1 rx0) rx1)) 4096))
    :use (s14-exp-endpoint-121
          (:instance s14-fit14-exp-row-carries-the-clamped-address-and-original-value
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          (:instance s14-fetch-exp-sampled-address-and-endpoint
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          (:instance s14-fetch-exp-registered-low-response
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          (:instance s14-exp-index-bounds
            (a (s14-fetch-exp-operand-bits (s14-public-native-high prior 1 rx0) rx1)))
          (:instance s14-fetch-exp-indexed-table-word-is-the-original-read
            (index (s14-exp-index-of
                     (s14-fetch-exp-operand-bits (s14-public-native-high prior 1 rx0) rx1))))
          (:instance s14-special-exp-issue-endpoint-contact
            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
          (:instance s14-special-exp-issue-low-contact
            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
          (:instance s14-special-exp-payload-reads-just-the-selected-response
            (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
          (:instance s14-special-exp-low-observer-is-the-packed-source-contact
            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
          (:instance s14-special-exp-endpoint-word-is-121-at-every-sample
            (snapshot (s14-public-native-pre (s14-intake-age-two-state prior rx0 rx1) 1 rx2))))
    :in-theory (union-theories '(s14-intake-special-source-p s14-intake-age-two-state
          s14-special-exp-issue-field s14-special-exp-state-word
          s14-fetch-exp-qualified-request-p natp unsigned-byte-p integer-range-p
          (:e member-equal) (:e bitp) (:e equal) (:e <) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
