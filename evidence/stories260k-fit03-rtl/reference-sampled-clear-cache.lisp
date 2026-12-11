(in-package "ACL2")
(include-book "reference-sampled-core-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-clear-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-cleared-memory-agreement-is-symmetric
  (implies (m5d-agree dirty a b) (m5d-agree dirty b a))
  :hints (("Goal"
           :expand ((m5d-agree dirty b a))
           :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))))))

(local (defthmd s03-empty-ram-agrees-with-the-reference-for-an-empty-cached-prefix
  (m5d-agree *m5d-head-writes* nil (m5d-full-ram rom nil))
  :hints (("Goal"
           :use ((:instance m5d-old-head-preserves-nonhead-cells (pos -1) (ram nil) (tape nil))
                 (:instance s03-cleared-memory-agreement-is-symmetric (dirty *m5d-head-writes*)
                            (b nil) (a (tp-run-plan (tp-head -1) nil rom nil))))
           :in-theory (e/d (m5d-full-ram tp-plan) (s03-cleared-memory-agreement-is-symmetric))))))

(local (defthmd s03-clearing-the-reference-cache-leaves-unrelated-fields-accessible
  (equal (tp-get key (tp-set field value s))
         (if (equal key field) value (tp-get key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(defthmd s03-the-released-reference-clear-establishes-the-cold-launch-numerical-invariant
  (let ((next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled))
                  (s03-sampled-reference-receives-clear-p sampled))
      (and (m5d-idle-numerical-p next rom)
           (equal (nfix (tp-get :cached next)) 0)
           (not (tp-get :plan next)) (not (tp-get :phase next)))))
  :hints (("Goal"
           :use (s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                 s03-empty-ram-agrees-with-the-reference-for-an-empty-cached-prefix)
           :in-theory (union-theories '(m5d-idle-numerical-p tp-reply ts-update
                                        s03-clearing-the-reference-cache-leaves-unrelated-fields-accessible
                                        mv-nth car-cons cdr-cons (:e zp) (:e nfix) (:e len) (:e take)
                                        (:e tp-get) (:e true-listp) (:e endp) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
