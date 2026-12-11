(in-package "SV")
(include-book "source-sampled-reusable-parked-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-reusable-sampled-reply-p (source ghost reference cursor rom)
  (and (s03-reusable-sampled-parked-state-p source ghost reference cursor rom)
       (not (acl2::tp-get :partial reference))
       (equal (nfix (acl2::tp-get :wait reference)) 0)
       (assoc-equal :rx reference)
       (assoc-equal :partial reference)))
