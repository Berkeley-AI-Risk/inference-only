(in-package "SV")
(include-book "source-pre-head-wide-product-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-opcodes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-sampled-wide-arithmetic-value-uses-the-three-numbered-operands
  (b* ((tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (args (cadr tx))
       (x (cadar args)) (y (cadadr args)) (z (cadr (nth 2 args))))
    (implies (and (member-equal code '(5 6 7)) (equal (car tx) (nth code *s14-operation-order*)))
      (equal (cadddr tx)
             (acl2::tp-value (nth code *s14-operation-order*) (list (list nil x) (list nil y) (list nil z))))))
  :hints (("Goal"
           :cases ((equal code 5) (equal code 6) (equal code 7))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction acl2::tp-value
                                        nth member-equal car-cons cdr-cons (:e zp) (:e <) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-wide-product-slot-with-matching-operands-retires-the-active-sampled-reference-value
  (b* ((issue (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car issue-and-work) common))))
       (held (s03-service-state-after-pins issue-and-work prior common))
       (retirement (mv-nth 1 (s03-work-edge (s03-source-edge-environment held retire-pin common))))
       (entry (list 1 0 pc 2 i j k ell pos limit))
       (decode (s14-progress-decode pc pos))
       (code (car decode))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (args (cadr tx))
       (x (cadar args)) (y (cadadr args)) (z (cadr (nth 2 args))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal code '(5 6 7)) (equal (nth 6 decode) 0)
                  (true-listp issue-and-work) (equal (len issue-and-work) 5)
                  (s03-released-uncancelled-core-pin-prefix-p issue-and-work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0)
                  (s03-wide-reference-operands-fit-p code x y z)
                  (s03-wide-product-argument-words-p issue code (loghead 64 x) (loghead 64 y) (loghead 64 z)))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) (loghead 64 (cadddr tx))))))
  :hints (("Goal"
           :use ((:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins issue-and-work))
                 (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (pin (car issue-and-work)) (age 2))
                 (:instance stories260k-fit03-a-released-pre-head-wide-product-follows-its-physical-pipeline-through-age-seven
                            (pins issue-and-work) (age 2)
                            (a (loghead 64 (cadar (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))))
                            (b (loghead 64 (cadadr (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))))
                            (c (loghead 64 (cadr (nth 2 (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))))))
                 (:instance stories260k-fit03-a-released-pre-head-wide-product-clock-has-the-measured-issue-store-and-pipeline-controls
                            (prior (s03-service-state-after-pins issue-and-work prior common)) (age 7) (pins retire-pin))
                 (:instance stories260k-fit03-the-complete-wide-product-slot-retires-the-reference-result-for-fitting-operands
                            (initial prior) (op (car (s14-progress-decode pc pos)))
                            (x (cadar (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
                            (y (cadadr (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
                            (z (cadr (nth 2 (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
                 (:instance s03-a-sampled-wide-arithmetic-value-uses-the-three-numbered-operands
                            (code (car (s14-progress-decode pc pos)))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p
                                        (:e len) (:e natp) (:e <) (:e binary-+) (:e equal) (:type-prescription len))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
