(in-package "SV")
(include-book "source-pre-head-scratch-reference-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-pre-head-scratch-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-marked-ordinary-scratch-word-agrees-p (bank probe saved ram marks)
  (b* ((row (s03-ordinary-reference-bank-row bank))
       (key (s03-ordinary-reference-address-from-flat bank probe)))
    (implies (and row (natp probe) (< probe (caddr row)) (acl2::s14-word-defined key marks))
      (equal (s03-saved-ordinary-scratch-word row probe saved)
             (loghead (cadr row) (acl2::tp-read key ram nil nil))))))

(local (defthmd s03-a-reference-scratch-word-has-no-mark-in-an-empty-ledger
  (not (acl2::s14-word-defined key nil))
  :hints (("Goal" :in-theory (enable acl2::s14-word-defined acl2::tp-get)))))

(defthm stories260k-fit03-the-new-reference-plan-needs-no-agreement-of-old-ordinary-scratch-words
  (s03-marked-ordinary-scratch-word-agrees-p bank probe saved ram nil)
  :hints (("Goal"
           :in-theory (union-theories '(s03-marked-ordinary-scratch-word-agrees-p
                                        s03-a-reference-scratch-word-has-no-mark-in-an-empty-ledger)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthm s03-a-proper-scratch-key-can-be-reconstructed-from-its-marked-group-and-bit
  (implies (and (true-listp key) (consp key) (true-listp dest) (consp dest)
                (equal (acl2::s14-cold-group key) (acl2::s14-cold-group dest))
                (equal (acl2::s14-cold-bit key) (acl2::s14-cold-bit dest)))
    (equal key dest))
  :hints (("Goal" :in-theory (e/d (acl2::s14-cold-group acl2::s14-cold-bit)
                                  (butlast last append))
           :use (s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index
                 (:instance s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index (key dest)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-a-marked-reference-write-requires-an-old-mark-only-for-a-distinct-key
  (implies (and (consp key) (true-listp key) (consp dest) (true-listp dest)
                (acl2::s14-word-defined key (acl2::s14-mark-word dest marks)))
    (or (equal key dest) (acl2::s14-word-defined key marks)))
  :hints (("Goal"
           :use (s03-a-proper-scratch-key-can-be-reconstructed-from-its-marked-group-and-bit
                 (:instance acl2::s14-exact-definition-after-a-cold-shadow-store
                            (acl2::a key) (acl2::b dest) (acl2::marks marks)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-the-resolved-array-probe-and-instruction-destination-are-proper-keys
  (and (true-listp (s03-ordinary-reference-address-from-flat bank probe))
       (consp (s03-ordinary-reference-address-from-flat bank probe))
       (true-listp (acl2::tp-address template indexes))
       (consp (acl2::tp-address template indexes)))
  :hints (("Goal" :in-theory (enable s03-ordinary-reference-address-from-flat acl2::tp-address acl2::tp-indices)))))

(defthm stories260k-fit03-a-released-pre-head-clock-maintains-each-ordinary-scratch-word-defined-by-the-reference-plan
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (row (s03-ordinary-reference-bank-row bank))
       (instruction (nth pc *s14-pc-insns*))
       (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
       (dest (acl2::tp-address (cadr instruction) indexes))
       (store (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
       (reference (if store (acl2::tp-write dest value ram) ram))
       (marks-next (if (and store (not (acl2::s14-outside-scratch (car dest))))
                       (acl2::s14-mark-word dest marks) marks)))
    (implies (and row (natp probe) (< probe (caddr row))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (implies store (equal (s03-head-contact "result" pre) (loghead 64 value)))
                  (s03-marked-ordinary-scratch-word-agrees-p bank probe prior ram marks))
      (s03-marked-ordinary-scratch-word-agrees-p bank probe next reference marks-next)))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-physical-pre-head-clock-refines-the-reference-write-on-each-matching-ordinary-scratch-word
                 (:instance s03-the-resolved-array-probe-and-instruction-destination-are-proper-keys
                            (template (cadr (nth pc *s14-pc-insns*)))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
                 (:instance s03-a-marked-reference-write-requires-an-old-mark-only-for-a-distinct-key
                            (key (s03-ordinary-reference-address-from-flat bank probe))
                            (dest (acl2::tp-address (cadr (nth pc *s14-pc-insns*))
                                    (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-marked-ordinary-scratch-word-agrees-p car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
