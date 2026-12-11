(in-package "SV")
(include-book "source-pre-head-simple-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-opcodes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-simple-values"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-a-released-simple-slot-with-matching-operands-retires-the-active-sampled-reference-value
  (b* (((mv issued issue &) (s03-work-edge (s03-source-edge-environment prior issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 2 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s14-progress-domain entry)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal code '(0 3 4 8 10 12 13))
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0)
                  (s03-simple-reference-arguments-agree-p (car tx) (cadr tx)
                    (s03-head-contact "arg0" issue) (s03-head-contact "arg1" issue) (s03-head-contact "arg2" issue)))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) (loghead 64 (cadddr tx))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (pin issue-pin) (age 2))
                 stories260k-fit03-a-released-simple-pre-head-slot-retires-the-result-of-its-measured-issue-arguments
                 (:instance stories260k-fit03-agreeing-simple-issue-words-compute-the-exact-sampled-reference-transaction-value
                            (a (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))
                            (w10 (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))
                            (exp (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
