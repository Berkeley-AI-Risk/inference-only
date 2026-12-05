(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rad-the-first-twenty-two-physical-digits-reach-the-proved-state
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp i) (equal (+ i (len pins)) 22) (unsigned-byte-p 45 rad)
       (ts-rad-running-pins-p pins prior) (ts-rad-matches i rad (car (append pins future)) prior))
    (ts-rad-matches 22 rad (car future) (ts-row-replay pins prior))))
  (equal (getpropc 'ts-rad-the-last-digit-installs-the-reference-square-root
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)))
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 45 rad) (ts-rad-running-p env)
        (equal (svex-eval (ts-slow-field t :iteration nil) env) 22) (ts-rad-matches 22 rad p prior))
   (equal (svex-eval (ts-sq-reg :answer nil) (ts-factor-rising-env p q prior))
          (acl2::tp-value :isqrt (list (list :immediate rad)))))))
  (equal (getpropc 'ts-rad-all-twenty-three-physical-digits-give-the-integer-square-root
                   'acl2::untranslated-theorem nil (w state))
         '(let ((rad (ts-rad-operand issue prior)))
  (implies (and (ts-rad-digit-window-p issue digits terminal prior)
                (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1))
     (equal (ts-rad-answer q (ts-rad-completed issue digits terminal prior))
            (acl2::tp-value :isqrt (list (list :immediate rad)))))))
  (equal (getpropc 'ts-rad-each-complete-normalization-square-root-writes-the-reference-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(let ((rad (ts-rad-value read prior))
       (pins (ts-rad-window-pins read hold issue digits terminal held store)))
  (implies (and (ts-rad-window-p read hold issue digits terminal held store prior)
                (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1))
       (equal (ts-rad-value next (ts-row-replay pins prior))
              (acl2::tp-value :isqrt (list (list :immediate rad)))))))
  (equal (getpropc 'ts-rad-all-model-rms-inputs-select-the-checked-hardware-domain
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (acl2::s14-a16-listp xs) (<= (len xs) 64))
   (let* ((ss (acl2::s14-rms-scan xs 0)) (rad (acl2::s14-m1-op :mac 10737 ss 256))
          (den (acl2::s14-m1-op :isqrt rad 0 0)))
      (and (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1)
           (posp den) (unsigned-byte-p 23 den)))))
  (equal (getpropc 'ts-rad-the-fitted-square-root-supplies-the-positive-model-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rad (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256))
        (pins (ts-rad-window-pins read hold issue digits terminal held store))
        (word (ts-rad-value next (ts-row-replay pins prior))))
  (implies (and (acl2::s14-a16-listp xs) (<= (len xs) 64)
        (ts-rad-window-p read hold issue digits terminal held store prior)
        (equal (ts-rad-value read prior) rad))
     (and (equal word (acl2::s14-m1-op :isqrt rad 0 0)) (posp word) (unsigned-byte-p 23 word)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalization-root-events-match)
