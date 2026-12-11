(in-package "ACL2")
(include-book "reference-sampled-timing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-sampler-effects-use-exact-v2-matching
  (let ((effects (mv-nth 1 (ts-sample-clock rom s))))
    (implies (s03-reference-sampler-timing-ready-p s)
      (equal (tp-v2-effects-okp effects observed) (equal effects observed))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-sampler-timing-ready-p ts-sample-clock
                                        tp-v2-effects-okp tp-v2-read-batch-p binary-append
                                        member-equal mv-nth car-cons cdr-cons (:e endp) (:e zp) (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-sampler-effects-of-an-actual-released-reference-pin-use-exact-v2-matching
  (let ((effects (mv-nth 1 (ts-cycle pins edge rom s))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (not (tp-get :plan s))
                  (s03-reference-sampler-timing-ready-p s)
                  (not (s03-sampled-reference-receives-clear-p s)))
      (equal (tp-v2-effects-okp effects observed) (equal effects observed))))
  :hints (("Goal"
           :use (s03-active-released-reference-pin-clock-without-clear-emits-the-sampler-operations
                 s03-sampler-effects-use-exact-v2-matching)
           :in-theory (union-theories '(s03-reference-sampler-timing-ready-p member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
