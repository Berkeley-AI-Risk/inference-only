(in-package "SV")
(include-book "source-fixed-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-every-inherited-model-key-has-a-concrete-value-before-extraction
  (let* ((common (s260-source-configuration)) (keys (strip-cars common)))
    (and (set-equiv keys *s03-common-config-keys*)
         (no-duplicatesp-equal keys)
         (integer-listp (strip-cdrs common))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-source-configuration) (:e strip-cars) (:e strip-cdrs)
                                       (:e no-duplicatesp-equal) (:e integer-listp) (:e set-equiv))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-fixed-source-configuration-has-202-concrete-values
  (let ((config (s03-fixed-source-configuration)))
    (and (equal (len config) 202)
         (no-duplicatesp-equal (strip-cars config))
         (integer-listp (strip-cdrs config))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-fixed-source-configuration) (:e len) (:e strip-cars)
                                       (:e strip-cdrs) (:e no-duplicatesp-equal) (:e integer-listp) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
