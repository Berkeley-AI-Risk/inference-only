(in-package "SV")
(include-book "source-sampled-parked-reply-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-binary-phase-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defun s03-split-released-reply-pins (pins edge rom reference)
  (if (or (endp pins) (not (equal (caar pins) 1)) (not (acl2::tp-get :tx reference)))
      (mv nil pins)
    (b* (((mv next & &) (acl2::ts-cycle (car pins) edge rom reference))
         ((mv prefix suffix) (s03-split-released-reply-pins (cdr pins) (1+ edge) rom next)))
      (mv (cons (car pins) prefix) suffix))))

(local (defthmd s03-the-reply-split-finds-the-real-release-prefix-and-first-stopping-clock
  (b* (((mv prefix suffix) (s03-split-released-reply-pins pins edge rom reference))
       (at (acl2::s03-sampled-reference-after-pins prefix edge rom reference)))
    (and (true-listp prefix) (equal (append prefix suffix) pins)
         (s03-reference-released-reply-prefix-p prefix edge rom reference)
         (implies (consp suffix)
           (or (not (equal (caar suffix) 1)) (not (acl2::tp-get :tx at))))))
  :hints (("Goal"
           :induct (s03-split-released-reply-pins pins edge rom reference)
           :in-theory (union-theories '(s03-split-released-reply-pins s03-reference-released-reply-prefix-p
                                        acl2::s03-sampled-reference-after-pins binary-append
                                        endp true-listp car-cons cdr-cons mv-nth (:e endp)
                                        (:e zp) (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-binary-reply-split-ends-at-exhaustion-reset-or-the-next-command
  (b* (((mv prefix suffix) (s03-split-released-reply-pins pins edge rom reference))
       (at (acl2::s03-sampled-reference-after-pins prefix edge rom reference)))
    (implies (acl2::tp-pins-p pins)
      (and (true-listp prefix) (equal (append prefix suffix) pins)
           (acl2::tp-pins-p prefix) (acl2::tp-pins-p suffix)
           (s03-reference-released-reply-prefix-p prefix edge rom reference)
           (implies (consp suffix)
             (and (acl2::tp-pins-p (list (car suffix)))
                  (or (equal (caar suffix) 0) (not (acl2::tp-get :tx at))))))))
  :hints (("Goal"
           :use (s03-the-reply-split-finds-the-real-release-prefix-and-first-stopping-clock
                 (:instance acl2::s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
                            (acl2::prefix (mv-nth 0 (s03-split-released-reply-pins pins edge rom reference)))
                            (acl2::suffix (mv-nth 1 (s03-split-released-reply-pins pins edge rom reference))))
                 (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin
                            (acl2::pins (mv-nth 1 (s03-split-released-reply-pins pins edge rom reference)))))
           :in-theory (union-theories '(acl2::tp-pins-p bitp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
