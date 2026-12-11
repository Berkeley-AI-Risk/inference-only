(in-package "SV")
(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-released-core-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defun s03-released-core-history-marks (pins frame marks)
  (if (endp pins)
      (cons t marks)
    (b* (((list & & & reference) frame)
         (pin (car pins))
         (rom (acl2::stories260k-fixed-rom)))
      (and (equal (car pin) 1)
           (not (acl2::tp-get :tx reference))
           (consp (acl2::tp-get :plan reference))
           (not (acl2::s03-sampled-reference-receives-clear-p reference))
           (s03-released-core-history-marks
             (cdr pins) (s03-sampled-hold-frame-step pin frame)
             (acl2::s03-reference-clock-scratch-marks rom reference marks))))))

(defund s03-arithmetic-frame-has-the-related-normalization-cache-p (frame tail marks)
  (b* (((list & & & sampled greedy shadow dirty &) frame)
       (rom (acl2::stories260k-fixed-rom)))
    (and (acl2::s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
         (subsetp-equal dirty acl2::*m5d-head-writes*)
         (acl2::s03-marked-normalization-lanes-are-clean-p marks dirty))))

(local (defthmd s03-one-clock-of-released-arithmetic-preserves-the-threaded-normalization-cache
  (b* (((list & & & reference) frame)
       (rom (acl2::stories260k-fixed-rom)))
    (implies (and (s03-arithmetic-frame-has-the-related-normalization-cache-p frame tail marks)
                  (equal (car pin) 1) (not (acl2::tp-get :tx reference))
                  (consp (acl2::tp-get :plan reference))
                  (not (acl2::s03-sampled-reference-receives-clear-p reference)))
      (s03-arithmetic-frame-has-the-related-normalization-cache-p
        (s03-sampled-hold-frame-step pin frame) tail
        (acl2::s03-reference-clock-scratch-marks rom reference marks))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-a-released-service-clock-preserves-the-paired-core-shadow-and-its-marked-normalization-invariant
                            (acl2::pins pin) (acl2::edge (cadr frame)) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::sampled (cadddr frame)) (acl2::greedy (car (cddddr frame)))
                            (acl2::shadow (cadr (cddddr frame))) (acl2::dirty (caddr (cddddr frame)))
                            (acl2::tail tail) (acl2::marks marks))
                 s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors)
           :in-theory (union-theories '(s03-arithmetic-frame-has-the-related-normalization-cache-p
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-released-active-arithmetic-prefix-preserves-the-cache-shadow-and-accumulated-normalization-marks
  (let ((marked (s03-released-core-history-marks pins frame marks)))
    (implies (and (s03-arithmetic-frame-has-the-related-normalization-cache-p frame tail marks)
                  (car marked))
      (s03-arithmetic-frame-has-the-related-normalization-cache-p
        (s03-sampled-hold-frame-after-pins pins frame) tail (cdr marked))))
  :hints (("Goal"
           :induct (s03-released-core-history-marks pins frame marks)
           :in-theory (union-theories '(s03-released-core-history-marks s03-sampled-hold-frame-after-pins
                                        endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-one-clock-of-released-arithmetic-preserves-the-threaded-normalization-cache
                            (pin (car pins)))))))
