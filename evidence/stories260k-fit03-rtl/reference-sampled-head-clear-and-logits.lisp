(in-package "ACL2")
(include-book "reference-sampled-head-clear-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-logit-sweep"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-released-history-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-reference-final-head-score-vector (rom pos ram tape)
  (let ((logits (tp-run-plan (list (s03-reference-head-clear-block pos)
                                   (s03-reference-head-logit-block pos))
                              ram rom tape)))
    (ts-read-logits 512 logits rom tape)))

(local (defthmd s03-the-staged-logit-score-vector-is-the-clear-block-followed-by-the-mac-block
  (equal (s03-reference-final-head-score-vector rom pos ram tape)
         (ts-read-logits
           512
           (tp-run-block 32768 (s03-reference-head-logit-block pos)
                         (tp-run-block 512 (s03-reference-head-clear-block pos) ram rom tape) rom tape)
           rom tape))
  :hints (("Goal"
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                            (index 0)))
           :in-theory (union-theories '(s03-reference-final-head-score-vector tp-run-plan
                                        car-cons cdr-cons (:e equal) (:e consp) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((mac-entry '(s03-sampled-reference-after-pins clear edge rom s))
         (scores '(s03-reference-final-head-score-vector rom pos (tp-get :ram s) (tp-get :tape s))))
    `(defthmd s03-the-actual-released-reference-head-clear-and-mac-pins-retire-the-staged-model-scores
       (implies (and (natp edge) (equal (len clear) 4096) (equal (len macs) 262144)
                     (s03-reference-logit-clear-pin-state-p rom pos s)
                     (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                     (s03-reference-logit-vector-fits-signed-words-p ,scores)
                     (s03-reference-service-prefix-is-released-and-uncancelled-p (append clear macs) edge rom s))
         (s03-reference-logit-retirement-history-p macs (+ edge 4096) rom ,mac-entry 0 ,scores))
       :hints (("Goal"
                :use ((:instance s03-the-reference-release-condition-splits-at-any-history-boundary
                                 (prefix clear) (suffix macs))
                      (:instance s03-the-exact-4096-released-clear-pins-run-the-clear-block-before-the-reference-macs
                                 (pins clear))
                      (:instance s03-the-exact-262144-released-reference-logit-clocks-install-the-completed-model-scores
                                 (pins macs) (edge (+ edge 4096)) (s ,mac-entry))
                      (:instance s03-the-staged-logit-score-vector-is-the-clear-block-followed-by-the-mac-block
                                 (ram (tp-get :ram s)) (tape (tp-get :tape s))))
                :in-theory (union-theories '(s03-reference-head-mac-entry-p s03-reference-logit-pin-state-p
                                             s03-reference-logit-completed-ram car-cons cdr-cons cons-equal
                                             (:e equal) (:e nfix) (:e binary-+) (:e unary--))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
