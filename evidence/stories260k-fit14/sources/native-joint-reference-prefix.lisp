; The original state carried by the fitted prefix is the state used by
; the scalar, K/V, and arithmetic width lemmas for literal pin histories.
(in-package "SV")

(include-book "native-joint-defined-scratch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-cache-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defun s14-joint-reference-shadow-prefix-induct
     (bank history edge rom prior phase ref marks defined shadow dirty)
   (if (endp history)
       (list prior phase ref marks defined shadow dirty)
     (let* ((pins (car history))
            (rst (car pins)) (rx (cadr pins))
            (next-ref (acl2::m5ds-next pins edge rom ref))
            (next-shadow (acl2::m5d-reference-cache-ghost-next rom ref next-ref shadow dirty)))
       (s14-joint-reference-shadow-prefix-induct bank (cdr history) (1+ edge) rom
         (s14-public-native-high prior rst rx)
         (s14-routed-uart-phase-next prior phase rst rx)
         next-ref (s14-original-service-cold-marks-next pins rom ref marks)
         (s14-scratch-service-defined-next bank pins rom ref defined)
         (car next-shadow) (cadr next-shadow))))))

(defthmd s14-joined-fitted-prefix-carries-the-original-state-of-the-same-pin-history
  (implies (natp edge)
    (equal (caddr (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined))
           (car (acl2::m5d-reference-cache-shadows-through history edge rom ref shadow dirty))))
  :hints (("Goal"
    :induct (s14-joint-reference-shadow-prefix-induct
              bank history edge rom prior phase ref marks defined shadow dirty)
    :in-theory (union-theories '(s14-joint-reference-shadow-prefix-induct
          (:induction s14-joint-reference-shadow-prefix-induct)
          s14-joint-defined-scratch-prefix acl2::m5d-reference-cache-shadows-through
          acl2::m5ds-next acl2::nfix-when-natp natp endp
          mv-nth (:e mv-nth) (:e zp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory)))))
