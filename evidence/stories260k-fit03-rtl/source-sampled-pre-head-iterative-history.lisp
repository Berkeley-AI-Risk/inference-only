(in-package "SV")
(include-book "source-sampled-pre-head-iterative-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-slot-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-fast-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-iterative-prefix-issue-operands-match-p (pins prior common engine age x d)
  (if (endp pins) t
    (b* ((pin (car pins))
         ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
         ((mv next & &) (s03-configured-source-edge prior pin common)))
      (and (s03-iterative-clock-issue-operands-match-p engine age pre x d)
           (s03-iterative-prefix-issue-operands-match-p (cdr pins) next common engine (1+ age) x d)))))

(local (defthmd s03-the-iterative-memory-invariant-provides-the-defined-working-cursor
  (implies (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
    (s14-progress-domain (s03-pre-head-saved-cursor prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-sampled-paired-core-run-projects-the-clocked-source-state
  (equal (car (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty age))
         (s03-service-state-after-pins pins prior (s260-source-configuration)))
  :hints (("Goal"
           :induct (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty age)
           :in-theory (union-theories '(s03-pre-head-source-and-reference-after-pins
                                        s03-service-state-after-pins endp car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-iterative-prefix-length-and-age-count-the-same-remaining-clock-steps
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) 127)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))))

(defthm stories260k-fit03-a-released-iterative-pre-retirement-prefix-preserves-the-sampled-memory-and-engine-state
  (b* ((common (s260-source-configuration))
       (other (if (equal engine :root) :divider :root))
       (frame (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty age))
       (next (car frame)) (sampled-next (cadr frame)) (greedy-next (caddr frame))
       (shadow-next (cadddr frame)) (dirty-next (nth 4 frame))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after-age (+ age (len pins)))
       (after (list 1 0 pc after-age i j k ell pos limit)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-eq engine '(:root :divider))
                  (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                  (s03-typed-idle-engine-p engine idle)
                  (s03-typed-idle-engine-p other (s03-iterative-engine-saved other prior))
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine age x d idle))
                  (natp age) (<= after-age 127)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-iterative-prefix-issue-operands-match-p pins prior common engine age x d))
      (and (equal next (s03-service-state-after-pins pins prior common))
           (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail shadow-next dirty-next marks)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks)
           (equal (s03-pre-head-saved-cursor next) after)
           (equal (nth 5 frame) after-age)
           (equal (s03-iterative-engine-saved engine next)
                  (s03-iterative-slot-registers engine after-age x d idle))
           (equal (s03-iterative-engine-saved other next) (s03-iterative-engine-saved other prior))
           (equal (acl2::tp-get :plan sampled-next) (acl2::tp-get :plan sampled))
           (equal (acl2::tp-get :ram sampled-next) (acl2::tp-get :ram sampled))
           (equal (acl2::tp-get :tape sampled-next) (acl2::tp-get :tape sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom sampled-next)
                  (acl2::s03-sampled-decoded-transaction rom sampled)))))
  :hints (("Goal"
           :induct (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty age)
           :in-theory (union-theories '(s03-pre-head-source-and-reference-after-pins
                                        s03-the-sampled-paired-core-run-projects-the-clocked-source-state
                                        s03-released-uncancelled-core-pin-prefix-p s03-service-state-after-pins
                                        (:induction s03-pre-head-source-and-reference-after-pins)
                                        s03-iterative-prefix-issue-operands-match-p
                                        s03-iterative-opcode member-equal (:e equal)
                                        endp len nth natp car-cons cdr-cons
                                        acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:e zp) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-iterative-prefix-length-and-age-count-the-same-remaining-clock-steps
                 s03-the-iterative-memory-invariant-provides-the-defined-working-cursor
                 (:instance s03-a-released-iterative-clock-advances-the-selected-engine-and-holds-the-other-idle-engine
                            (common (s260-source-configuration)) (pins (car pins)))
                 (:instance s03-before-iterative-retirement-a-quiet-clock-keeps-the-matched-reference-transaction-and-memory
                            (pin (car pins)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins (car pins))))))
  :rule-classes nil)
