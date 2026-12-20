(in-package "SV")

(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-hidden-rms-reference (selector frame image)
  (let* ((metadata (acl2::ssv-region image 214248 2))
         (gamma (acl2::ssv-region image (+ 211800 (* 10 selector)) 10))
         (multiplier (acl2::ssv-meta-multiplier metadata selector))
         (source (- (acl2::ssv-meta-exponent metadata selector) 27)))
    (acl2::ssv-normalize
     (acl2::ssv-gamma-products (acl2::ssv-rms-unit frame) gamma 0 multiplier) source)))
