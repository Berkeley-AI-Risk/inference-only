(in-package "SV")
(include-book "source-sampled-pre-head-marked-cache-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-related-hold-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-working-plan-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-released-arithmetic-mark-tracking-composes-at-the-threaded-frame
  (let ((result (s03-released-core-history-marks prefix frame marks)))
    (equal (s03-released-core-history-marks (append prefix suffix) frame marks)
           (and (car result)
                (s03-released-core-history-marks
                  suffix (s03-sampled-hold-frame-after-pins prefix frame) (cdr result)))))
  :hints (("Goal"
           :induct (s03-released-core-history-marks prefix frame marks)
           :in-theory (union-theories '(s03-released-core-history-marks s03-sampled-hold-frame-after-pins
                                        binary-append endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s03-a-released-active-terminal-pin-updates-marks-and-preserves-plan-typing-and-tape
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & reference) frame)
       (next (s03-sampled-hold-frame-step pin frame))
       (after (cadddr next)))
    (implies (and (equal (car pin) 1) (not (acl2::s03-sampled-reference-receives-clear-p reference))
                  (consp (acl2::tp-get :plan reference)) (not (acl2::tp-get :tx reference))
                  (true-listp (acl2::tp-get :plan reference)))
      (and (equal (s03-released-core-history-marks (list pin) frame marks)
                  (cons t (acl2::s03-reference-clock-scratch-marks rom reference marks)))
           (true-listp (acl2::tp-get :plan after))
           (equal (acl2::tp-get :tape after) (acl2::tp-get :tape reference)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-released-sampled-service-clock-keeps-the-working-plan-proper-and-retains-the-logical-tape
                            (acl2::pin pin) (acl2::edge (cadr frame))
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::s (cadddr frame)))
                 s03-the-first-four-hold-frame-fields-are-the-paired-observer-step)
           :in-theory (union-theories '(s03-released-core-history-marks endp car-cons cdr-cons
                                        (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
