(in-package "SV")
(include-book "source-sampler-reference-gap-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-gap-word-projection-after-a-reference-field-update
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal field key) value (acl2::tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(defthmd s03-the-reference-gap-pin-saves-the-integer-difference-without-truncation
  (b* ((maximum (acl2::tp-get :maximum sampled))
       (score (acl2::tp-get :row-data sampled))
       (next (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (equal (acl2::tp-get :phase sampled) :gap)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (integerp maximum) (integerp score))
      (equal (acl2::tp-get :difference next) (- maximum score))))
  :hints (("Goal"
           :use ((:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (acl2::s sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom)
                            (acl2::field :difference)))
           :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update ifix
                                        s03-gap-word-projection-after-a-reference-field-update
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-a-related-gap-pin-saves-the-exact-nonnegative-forty-bit-difference-in-both-models
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv next pre &) (s03-work-edge env))
       (saved (s03-service-sampler-state prior))
       (row (acl2::tp-get :row sampled))
       (maximum (acl2::tp-get :maximum sampled))
       (score (acl2::tp-get :row-data sampled))
       (reference (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (equal (acl2::tp-get :phase sampled) :gap)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* pre))
                  (equal (car saved) 2) (equal (nth 1 saved) row) (unsigned-byte-p 9 row)
                  (equal (nth 3 saved) (loghead 40 maximum)) (equal (nth 5 saved) (loghead 40 score))
                  (signed-byte-p 40 maximum) (signed-byte-p 40 score) (<= score maximum))
      (and (equal (nth 6 (s03-service-sampler-state next)) (acl2::tp-get :difference reference))
           (unsigned-byte-p 40 (acl2::tp-get :difference reference)))))
  :hints (("Goal"
           :use (s03-the-reference-gap-pin-saves-the-integer-difference-without-truncation
                 (:instance acl2::ts-signed-score-difference-fits-the-fitted-word
                            (acl2::best (acl2::tp-get :maximum sampled)) (acl2::score (acl2::tp-get :row-data sampled)))
                 (:instance s03-observed-sampler-gap-matches-its-reference-record-when-the-saved-operands-agree
                            (reference sampled)
                            (seed (nth 3 (s03-measured-paths *s03-sampler-service-paths*
                                           (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (index (nth 5 (s03-measured-paths *s03-sampler-service-paths*
                                            (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (payload (nth 6 (s03-measured-paths *s03-sampler-service-paths*
                                              (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))))
           :in-theory (union-theories '(s03-source-isolated-sampler-controls-p
                                        signed-byte-p integer-range-p (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
