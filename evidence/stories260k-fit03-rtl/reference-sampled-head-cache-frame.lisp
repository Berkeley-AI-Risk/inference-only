(in-package "ACL2")
(include-book "reference-sampled-head-completed-ram"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defconst *s03-logit-row-keys* (m5d-vector-keys :logit 512))

(local (defund s03-logit-blocks (pos)
  (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos))))

(local (defthmd s03-the-logit-blocks-have-position-independent-cache-exclusion
  (and (m5d-canonicalizable (s03-logit-blocks pos))
       (equal (m5d-canonical-plan (s03-logit-blocks pos)) (s03-logit-blocks 0)))
  :hints (("Goal" :in-theory (enable s03-logit-blocks s03-reference-head-clear-block
                                     s03-reference-head-logit-block tp-head tp-rms tp-block)))))

(local (defthmd s03-every-write-of-the-clear-and-mac-plans-is-a-logit-row
  (m5d-plan-only-writes (s03-logit-blocks pos) *s03-logit-row-keys*)
  :hints (("Goal"
           :use (s03-the-logit-blocks-have-position-independent-cache-exclusion
                 (:instance m5d-canonical-writes (plan (s03-logit-blocks pos)) (dirty *s03-logit-row-keys*)))
           :in-theory (union-theories '((:e s03-logit-blocks) (:e m5d-plan-only-writes) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-running-both-head-logit-blocks-is-the-measured-clear-then-mac-computation
  (let* ((clear (s03-reference-head-clear-block pos))
         (mac (s03-reference-head-logit-block pos)))
    (equal (tp-run-plan (s03-logit-blocks pos) ram rom tape)
           (tp-run-block 32768 mac (tp-run-block 512 clear ram rom tape) rom tape)))
  :hints (("Goal"
           :expand ((tp-run-plan (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)) ram rom tape)
                    (:free (saved) (tp-run-plan (list (s03-reference-head-logit-block pos)) saved rom tape))
                    (:free (saved) (tp-run-plan nil saved rom tape)))
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule (index 0)))
           :in-theory (union-theories '(s03-logit-blocks car-cons cdr-cons (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-key-or-value-cache-address-is-outside-the-logit-rows
  (implies (member-eq bank '(:kc :vc))
    (not (member-equal (m5d-key (list bank layer position column)) (m5d-vector-keys :logit count))))
  :hints (("Goal" :induct (m5d-vector-keys :logit count)
           :in-theory (enable m5d-vector-keys m5d-key)))))

(make-event
  (let* ((tape '(tp-get :tape s)) (ram '(tp-get :ram s))
         (after '(s03-sampled-reference-after-pins (append clear macs) edge rom s))
         (key '(list bank layer position column)))
    `(defthmd s03-the-completed-released-reference-head-preserves-every-key-and-value-cache-word
       (implies (and (member-eq bank '(:kc :vc)) (natp edge)
                     (equal (len clear) 4096) (equal (len macs) 262144)
                     (s03-reference-logit-clear-pin-state-p rom pos s)
                     (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                     (s03-reference-service-prefix-is-released-and-uncancelled-p (append clear macs) edge rom s))
         (equal (tp-read ,key (tp-get :ram ,after) nil nil) (tp-read ,key ,ram nil nil)))
       :hints (("Goal"
                :use (s03-the-actual-completed-reference-head-saves-exactly-the-clear-and-tied-mac-result-ram
                      s03-every-write-of-the-clear-and-mac-plans-is-a-logit-row
                      (:instance m5d-agree-self (dirty *s03-logit-row-keys*) (ram ,ram))
                      (:instance m5d-checked-writes (dirty *s03-logit-row-keys*) (plan (s03-logit-blocks pos))
                                 (a ,ram) (b ,ram) (tape ,tape))
                      (:instance s03-running-both-head-logit-blocks-is-the-measured-clear-then-mac-computation
                                 (ram ,ram) (tape ,tape))
                      (:instance s03-a-key-or-value-cache-address-is-outside-the-logit-rows (count 512))
                      (:instance m5d-equal-read (dirty *s03-logit-row-keys*) (addr ,key)
                                 (a (tp-get :ram ,after)) (b ,ram) (rom nil) (tape nil)))
                :in-theory (union-theories '((:e m5d-vector-keys) (:e equal)) (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
