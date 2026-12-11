(in-package "ACL2")
(include-book "reference-sampled-core-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-reference-ram-agreement-is-symmetric
  (implies (m5d-agree dirty a b)
    (m5d-agree dirty b a))
  :hints (("Goal"
           :expand ((m5d-agree dirty b a))
           :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-the-reset-reference-memory-is-empty-outside-the-head
  (m5d-agree *m5d-head-writes* nil (m5d-full-ram rom nil))
  :hints (("Goal"
           :use ((:instance m5d-old-head-preserves-nonhead-cells (pos -1) (ram nil) (tape nil))
                 (:instance s03-reference-ram-agreement-is-symmetric (dirty *m5d-head-writes*)
                            (a (tp-run-plan (tp-head -1) nil rom nil)) (b nil)))
           :in-theory (union-theories '(m5d-full-ram tp-plan (:e zp) (:e len)
                                        (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-reference-reset-establishes-the-idle-numerical-invariant-with-an-empty-cache
  (and (m5d-idle-numerical-p (ts-reset) rom)
       (equal (nfix (tp-get :cached (ts-reset))) 0)
       (equal (tp-get :tape (ts-reset)) nil)
       (equal (tp-get :plan (ts-reset)) nil)
       (equal (tp-get :phase (ts-reset)) nil))
  :hints (("Goal"
           :use (s03-the-reset-reference-memory-is-empty-outside-the-head)
           :in-theory (union-theories '(m5d-idle-numerical-p (:e ts-reset) (:e tp-get)
                                        (:e nfix) (:e true-listp) (:e len) (:e take)
                                        (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
