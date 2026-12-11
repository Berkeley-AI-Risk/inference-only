(in-package "ACL2")
(include-book "reference-sampled-slot-pin-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin
  (implies (and (consp pins) (tp-pins-p pins))
    (and (tp-pins-p (list (car pins))) (tp-pins-p (cdr pins))))
  :hints (("Goal" :in-theory (enable tp-pins-p)
           :do-not-induct t)))

(defthmd s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
  (b* (((mv prefix suffix) (s03-split-released-slot-pins budget pins edge rom reference))
       (next (s03-sampled-reference-after-pins prefix edge rom reference)))
    (implies (tp-pins-p pins)
      (and (true-listp prefix)
           (equal (append prefix suffix) pins)
           (<= (len prefix) (nfix budget))
           (tp-pins-p prefix) (tp-pins-p suffix)
           (s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom reference)
           (implies (and (consp suffix) (< (len prefix) (nfix budget)))
             (and (tp-pins-p (list (car suffix)))
                  (or (equal (caar suffix) 0) (s03-sampled-reference-receives-clear-p next)))))))
  :hints (("Goal"
           :use ((:instance s03-the-released-slot-split-reconstructs-the-original-pins-at-the-exact-boundary
                            (count budget) (s reference))
                 (:instance s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
                            (prefix (mv-nth 0 (s03-split-released-slot-pins budget pins edge rom reference)))
                            (suffix (mv-nth 1 (s03-split-released-slot-pins budget pins edge rom reference))))
                 (:instance s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin
                            (pins (mv-nth 1 (s03-split-released-slot-pins budget pins edge rom reference)))))
           :in-theory (union-theories '(tp-pins-p bitp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
