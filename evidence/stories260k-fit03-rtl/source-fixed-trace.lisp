(in-package "SV")
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-fixed-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-trained-service-history (prior pins)
  (s03-configured-source-history prior pins (s260-source-configuration)))

(defthm stories260k-fit03-trained-source-has-one-record-per-input-pair
  (equal (len (s03-trained-service-history prior pins)) (len pins))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-configured-source-history-has-one-observation-per-pin-pair
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-service-history) (theory 'minimal-theory))))
  :rule-classes nil)
