(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defund s03-pre-head-opcode-encodes-template-p (pc pos)
  (let ((code (car (s14-progress-decode pc pos))))
    (and (unsigned-byte-p 4 code)
         (equal (nth code *s14-operation-order*) (car (nth pc *s14-pc-insns*)))))))

(local (defun s03-pre-head-opcodes-match-templates-p (count pos)
  (if (zp count) t
    (and (s03-pre-head-opcode-encodes-template-p (1- count) pos)
         (s03-pre-head-opcodes-match-templates-p (1- count) pos)))))

(local (defun s03-pre-head-opcodes-match-at-all-positions-p (count)
  (if (zp count) t
    (and (s03-pre-head-opcodes-match-templates-p 98 (1- count))
         (s03-pre-head-opcodes-match-at-all-positions-p (1- count))))))

(local (defthmd s03-the-fit03-pre-head-opcode-table-matches-at-every-position
  (s03-pre-head-opcodes-match-at-all-positions-p 128)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-head-opcodes-match-at-all-positions-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-fit03-opcode-table-covers-a-position-within-its-bound
  (implies (and (natp pos) (< pos (nfix count)) (s03-pre-head-opcodes-match-at-all-positions-p count))
    (s03-pre-head-opcodes-match-templates-p 98 pos))
  :hints (("Goal"
           :induct (s03-pre-head-opcodes-match-at-all-positions-p count)
           :in-theory (e/d (s03-pre-head-opcodes-match-at-all-positions-p)
                           (s03-pre-head-opcodes-match-templates-p))))))

(local (defthmd s03-the-checked-fit03-opcode-row-covers-an-instruction-within-its-bound
  (implies (and (natp pc) (< pc (nfix count)) (s03-pre-head-opcodes-match-templates-p count pos))
    (s03-pre-head-opcode-encodes-template-p pc pos))
  :hints (("Goal"
           :induct (s03-pre-head-opcodes-match-templates-p count pos)
           :in-theory (e/d (s03-pre-head-opcodes-match-templates-p)
                           (s03-pre-head-opcode-encodes-template-p))))))

(defthmd s03-the-fit03-pre-head-decoder-encodes-the-reference-template-operation
  (let ((code (car (s14-progress-decode pc pos))))
    (implies (and (natp pc) (< pc 98) (unsigned-byte-p 7 pos))
      (and (unsigned-byte-p 4 code)
           (equal (nth code *s14-operation-order*) (car (nth pc *s14-pc-insns*))))))
  :hints (("Goal"
           :use (s03-the-fit03-pre-head-opcode-table-matches-at-every-position
                 (:instance s03-the-checked-fit03-opcode-table-covers-a-position-within-its-bound (count 128))
                 (:instance s03-the-checked-fit03-opcode-row-covers-an-instruction-within-its-bound (count 98)))
           :in-theory (union-theories '(s03-pre-head-opcode-encodes-template-p unsigned-byte-p integer-range-p natp
                                        (:e nfix) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-operation-in-a-decoded-sampled-transaction-is-the-operation-of-its-template
  (equal (car (acl2::s03-sampled-decoded-transaction rom sampled))
         (caar (acl2::s03-sampled-decoded-instruction sampled)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction car-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (transaction (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (unsigned-byte-p 4 code)
           (equal (s03-head-contact "op" pre) code)
           (equal (nth code *s14-operation-order*) (car transaction)))))
  :hints (("Goal"
           :use (s03-the-fit03-pre-head-decoder-encodes-the-reference-template-operation
                 s03-the-operation-in-a-decoded-sampled-transaction-is-the-operation-of-its-template
                 s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p len true-listp
                                        nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
