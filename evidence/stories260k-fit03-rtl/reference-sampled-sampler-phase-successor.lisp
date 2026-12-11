(in-package "ACL2")
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-reference-preterminal-sampler-next-phase (phase row index)
  (case phase
    (:read-score :gap)
    (:gap :lookup)
    (:lookup :sum)
    (:sum (if (equal (nfix row) 511) :draw-sum :read-score))
    (:draw-sum :draw-rot)
    (:draw-rot :multiply)
    (:multiply (if (equal (nfix index) 63) :read-mass :multiply))
    (:read-mass :cross)
    (:cross :read-mass)
    (otherwise phase)))

(local (defthmd s03-a-reference-sampler-phase-update-reads-back-the-selected-field
  (equal (tp-get field (tp-set key value sampled))
         (if (equal field key) value (tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(defthmd s03-an-uncancelled-nonterminal-reference-sampler-pin-follows-its-phase-successor
  (let* ((next (mv-nth 0 (ts-cycle pins edge rom sampled)))
         (phase (tp-get :phase sampled))
         (row (tp-get :row sampled))
         (index (tp-get :bit-index sampled)))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (not (tp-get :plan sampled)) phase
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (implies (equal :cross phase) (< (nfix row) 511)))
      (equal (tp-get :phase next) (s03-reference-preterminal-sampler-next-phase phase row index))))
  :hints (("Goal"
           :use ((:instance s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (s sampled) (field :phase)))
           :in-theory (union-theories '(s03-reference-preterminal-sampler-next-phase ts-sample-clock ts-update ts-write-row
                                        s03-a-reference-sampler-phase-update-reads-back-the-selected-field
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
