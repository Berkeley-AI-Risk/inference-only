(in-package "SV")
(include-book "source-pre-head-iterative-result"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-iterative-reference-transaction-evaluates-its-plain-arithmetic-operation
  (let* ((tx (acl2::tp-transaction decoded ram rom tape)) (op (car tx)))
    (implies (member-equal op '(:div :isqrt))
      (equal (cadddr tx) (acl2::tp-value op (cadr tx)))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-transaction member-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-fitting-signed-iterative-operand-decodes-from-its-exact-64-bit-word
  (implies (signed-byte-p 64 word)
    (equal (logext 64 (loghead 64 word)) word))
  :hints (("Goal"
           :in-theory (enable bitops::cancel-loghead-under-logext acl2::logext-identity)))))

(defthmd s03-the-sampled-iterative-transaction-value-uses-the-physical-slot-operands
  (b* ((tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (engine (if (equal (car tx) :isqrt) :root :divider))
       (words (s03-sampled-iterative-operand-words tx)))
    (implies (and (member-equal (car tx) '(:div :isqrt))
                  (implies (equal (car tx) :div) (signed-byte-p 64 (cadar (cadr tx)))))
      (equal (cadddr tx)
             (s03-iterative-retirement-reference-value engine (car words) (cadr words)))))
  :hints (("Goal"
           :use ((:instance s03-the-iterative-reference-transaction-evaluates-its-plain-arithmetic-operation
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-a-fitting-signed-iterative-operand-decodes-from-its-exact-64-bit-word
                            (word (cadar (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
           :in-theory (union-theories '(s03-sampled-iterative-operand-words s03-iterative-retirement-reference-value
                                        acl2::s03-sampled-decoded-transaction acl2::tp-value member-equal
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-matched-iterative-store-preserves-the-sampled-memory-invariant-and-restores-both-engines
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (cursor (list 1 0 pc 127 i j k ell pos limit))
       (other (if (equal engine :root) :divider :root))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled marks))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-eq engine '(:root :divider))
                  (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p engine idle)
                  (s03-typed-idle-engine-p other (s03-iterative-engine-saved other prior))
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine 127 x d idle))
                  (equal (s03-iterative-retirement-reference-value engine x d) value))
      (and (equal (s03-head-contact "store" pre) 1)
           (equal (s03-head-contact "result" pre) (loghead 64 value))
           (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next)
           (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root next))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use ((:instance s03-the-released-iterative-retirement-emits-the-reference-word-and-restores-typed-idle
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-a-fault-free-pre-head-clock-with-a-correct-retirement-preserves-the-complete-memory-invariant
                            (age 127)))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
