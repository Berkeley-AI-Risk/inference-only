(in-package "ACL2")
(include-book "reference-final-normalization-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "projection-saturation/projection-saturation" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-final-normalization-divided-word (lane rom tape)
  (let* ((pos (1- (len tape)))
         (index (m5d-pc-index 97 0 pos lane 0 0)))
    (tp-read '(:a) (m5d-computational-prefix-at-site 97 index 0 pos rom tape) rom tape)))

(local (defthmd s03-the-final-saturation-plan-selects-its-fourth-instruction-and-reads-scalar-a
  (implies (natp lane)
    (equal (tp-transaction (tp-decode (cadddr (tp-rms :final :x 64 0 pos)) (+ (* 4 lane) 3))
                           ram rom tape)
           (let ((args (list (list '(:a) (tp-read '(:a) ram rom tape)))))
             (list :sat args (list :n lane) (tp-value :sat args)))))
  :hints (("Goal"
           :use ((:instance s14-row-major-digits (r lane) (cols 4) (j 3)))
           :in-theory (e/d (tp-rms tp-block tp-decode tp-transaction tp-args tp-address
                           tp-indices tp-index tp-loop-env tp-product tp-get)
                          (tp-read tp-value floor mod))
           :do-not-induct t))))

(local (defthmd s03-the-final-saturation-site-is-the-fourth-clock-in-the-canonical-lane-block
  (implies (natp lane)
    (and (equal (m5d-pc-index 97 0 pos lane 0 0) (+ (* 4 lane) 3))
         (equal (m5d-source-block 97 0 pos) (cadddr (tp-rms :final :x 64 0 pos)))))
  :hints (("Goal"
           :in-theory (enable m5d-pc-index m5d-pc-dim m5d-flat-index m5d-within-block m5d-body-width
                              m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region m5d-source-block
                              tp-head tp-rms tp-block nth nthcdr)
           :do-not-induct t))))

(defthm stories260k-fit03-the-final-saturation-transaction-applies-signed-saturation-to-the-divided-reference-scalar
  (implies (natp lane)
    (let ((args (list (list '(:a) (s03-reference-final-normalization-divided-word lane rom tape)))))
      (equal (s03-reference-final-normalization-retirement lane rom tape)
             (list :sat args (list :n lane) (tp-value :sat args)))))
  :hints (("Goal"
           :use ((:instance s03-the-final-saturation-site-is-the-fourth-clock-in-the-canonical-lane-block
                            (pos (1- (len tape))))
                 (:instance s03-the-final-saturation-plan-selects-its-fourth-instruction-and-reads-scalar-a
                            (pos (1- (len tape)))
                            (ram (m5d-computational-prefix-at-site 97 (m5d-pc-index 97 0 (1- (len tape)) lane 0 0)
                                                                   0 (1- (len tape)) rom tape))))
           :in-theory (union-theories '(s03-reference-final-normalization-divided-word
                                        s03-reference-final-normalization-retirement)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
