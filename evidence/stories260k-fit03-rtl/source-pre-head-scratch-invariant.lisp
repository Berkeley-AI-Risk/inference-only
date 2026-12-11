(in-package "SV")
(include-book "source-pre-head-scratch-marked-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-reads"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun-sk s03-marked-ordinary-banks-agree-p (saved ram marks)
  (forall bank-address
    (s03-marked-ordinary-scratch-word-agrees-p (car bank-address) (cdr bank-address) saved ram marks)))

(defthm stories260k-fit03-starting-a-reference-plan-with-no-marks-allows-arbitrary-old-ordinary-scratch-contents
  (s03-marked-ordinary-banks-agree-p saved ram nil)
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-new-reference-plan-needs-no-agreement-of-old-ordinary-scratch-words
                            (bank (car (s03-marked-ordinary-banks-agree-p-witness saved ram nil)))
                            (probe (cdr (s03-marked-ordinary-banks-agree-p-witness saved ram nil)))))
           :expand ((s03-marked-ordinary-banks-agree-p saved ram nil))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defthm stories260k-fit03-a-released-ready-intake-carries-the-reference-bits-for-every-requested-ordinary-operand
  (b* (((mv & pre post) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (row (s03-ordinary-reference-bank-row bank))
       (instruction (nth pc *s14-pc-insns*))
       (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
    (implies (and row (natp pc) (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (member-equal key (s03-ordinary-reference-read-keys bank (cddr instruction) indexes))
                  (acl2::s14-ready-scratch-args (cddr instruction) indexes marks)
                  (s03-marked-ordinary-banks-agree-p prior ram marks))
      (equal (svex-env-lookup (s260-array-q-key (car row)) post)
             (loghead (cadr row) (acl2::tp-read key ram nil nil)))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-intake-clock-reads-the-selected-marked-ordinary-reference-key-from-the-physical-array
                 (:instance s03-marked-ordinary-banks-agree-p-necc
                            (saved prior)
                            (bank-address (cons bank (s03-ordinary-scratch-intake-address bank pc
                                                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-marked-ordinary-scratch-word-agrees-p car-cons cdr-cons)
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
