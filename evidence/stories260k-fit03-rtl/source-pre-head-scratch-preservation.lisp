(in-package "SV")
(include-book "source-pre-head-scratch-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-reference-ordinary-scratch-after-clock (cursor value ram marks)
  (b* (((list & & pc age i j k ell pos &) cursor)
       (instruction (nth pc *s14-pc-insns*))
       (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
       (dest (acl2::tp-address (cadr instruction) indexes))
       (retire (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))))
    (cons (if retire (acl2::tp-write dest value ram) ram)
          (if (and retire (not (acl2::s14-outside-scratch (car dest))))
              (acl2::s14-mark-word dest marks) marks))))

(local (defthmd s03-the-canonical-clock-transfers-one-coordinate-of-the-marked-ordinary-banks
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       ((cons next-ram next-marks) (s03-reference-ordinary-scratch-after-clock cursor value ram marks))
       (retire (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
       ((cons bank probe) bank-address))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (implies retire (equal (s03-head-contact "result" pre) (loghead 64 value)))
                  (s03-marked-ordinary-banks-agree-p prior ram marks))
      (s03-marked-ordinary-scratch-word-agrees-p bank probe next next-ram next-marks)))
  :hints (("Goal"
           :use ((:instance s03-marked-ordinary-banks-agree-p-necc (saved prior))
                 (:instance stories260k-fit03-a-released-pre-head-clock-maintains-each-ordinary-scratch-word-defined-by-the-reference-plan
                            (bank (car bank-address)) (probe (cdr bank-address))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-ordinary-scratch-after-clock
                                          s03-marked-ordinary-scratch-word-agrees-p car-cons cdr-cons)
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-pre-head-clock-preserves-agreement-on-all-ordinary-scratch-words-marked-by-the-reference
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       ((cons next-ram next-marks) (s03-reference-ordinary-scratch-after-clock cursor value ram marks))
       (retire (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (implies retire (equal (s03-head-contact "result" pre) (loghead 64 value)))
                  (s03-marked-ordinary-banks-agree-p prior ram marks))
      (s03-marked-ordinary-banks-agree-p next next-ram next-marks)))
  :hints (("Goal"
           :use ((:instance s03-the-canonical-clock-transfers-one-coordinate-of-the-marked-ordinary-banks
                            (bank-address
                             (let ((next (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin common))))
                                   (updated (s03-reference-ordinary-scratch-after-clock
                                             (list 1 0 pc age i j k ell pos limit) value ram marks)))
                               (s03-marked-ordinary-banks-agree-p-witness next (car updated) (cdr updated))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-marked-ordinary-banks-agree-p car-cons cdr-cons)
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
