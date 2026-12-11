(in-package "SV")
(include-book "source-pre-head-reference-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-released-uncancelled-core-pin-prefix-p (pins prior common)
  (if (endp pins) t
    (b* ((pin (car pins))
         ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
         ((mv next & &) (s03-configured-source-edge prior pin common)))
      (and (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
           (s03-released-uncancelled-core-pin-prefix-p (cdr pins) next common)))))
