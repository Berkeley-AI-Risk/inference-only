(in-package "SV")
(include-book "source-sampled-pre-head-fast-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-quiet-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-exponential-healthy-issue-prefix-p (pins prior common age)
  (if (endp pins) t
    (b* ((pin (car pins))
         ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
         ((mv next & &) (s03-configured-source-edge prior pin common)))
      (and (implies (equal age 2)
             (and (equal (s03-head-contact "exp_valid" pre) 1)
                  (equal (s03-head-contact "exp_fault" pre) 0)
                  (equal (s03-head-contact "exp_range" pre) 0)))
           (s03-exponential-healthy-issue-prefix-p (cdr pins) next common (1+ age))))))

(local (defthmd s03-the-exponential-memory-invariant-gives-a-defined-cursor
  (implies (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
    (s14-progress-domain (s03-pre-head-saved-cursor prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-exponential-prefix-age-agrees-after-the-next-clock
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-the-exponential-paired-execution-projects-the-actual-saved-source
  (equal (car (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty age))
         (s03-service-state-after-pins pins prior (s260-source-configuration)))
  :hints (("Goal"
           :induct (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty age)
           :in-theory (union-theories '(s03-pre-head-source-and-reference-after-pins
                                        s03-service-state-after-pins endp car-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-every-released-healthy-exponential-pre-retirement-prefix-preserves-the-sampled-transaction-and-memory-relation
  (b* ((common (s260-source-configuration))
       (frame (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty age))
       (next (car frame)) (sampled-next (cadr frame)) (greedy-next (caddr frame))
       (shadow-next (cadddr frame)) (dirty-next (nth 4 frame))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (+ age (len pins)) i j k ell pos limit)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (member-equal pc '(48 76)) (natp age)
                  (<= (+ age (len pins)) 7)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-exponential-healthy-issue-prefix-p pins prior common age))
      (and (equal next (s03-service-state-after-pins pins prior common))
           (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail shadow-next dirty-next marks)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks)
           (equal (s03-pre-head-saved-cursor next) after)
           (equal (nth 5 frame) (+ age (len pins)))
           (equal (acl2::tp-get :plan sampled-next) (acl2::tp-get :plan sampled))
           (equal (acl2::tp-get :ram sampled-next) (acl2::tp-get :ram sampled))
           (equal (acl2::tp-get :tape sampled-next) (acl2::tp-get :tape sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom sampled-next)
                  (acl2::s03-sampled-decoded-transaction rom sampled)))))
  :hints (("Goal"
           :induct (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty age)
           :in-theory (union-theories '(s03-pre-head-source-and-reference-after-pins
                                        s03-the-exponential-paired-execution-projects-the-actual-saved-source
                                        s03-released-uncancelled-core-pin-prefix-p s03-service-state-after-pins
                                        (:induction s03-pre-head-source-and-reference-after-pins)
                                        s03-exponential-healthy-issue-prefix-p
                                        endp len nth natp car-cons cdr-cons
                                        acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:e zp) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-the-exponential-prefix-age-agrees-after-the-next-clock
                 s03-the-exponential-memory-invariant-gives-a-defined-cursor
                 (:instance s03-a-released-exponential-clock-has-quiet-fault-checks-if-its-issue-response-is-healthy
                            (common (s260-source-configuration)) (pin (car pins)))
                 (:instance s03-before-exponential-retirement-a-fault-free-clock-keeps-the-current-transaction-ready
                            (pin (car pins)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins (car pins))))))
  :rule-classes nil)
