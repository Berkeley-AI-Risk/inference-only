(in-package "SV")
(include-book "source-pre-head-iterative-slot-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-iterative-slot-busy-bit (engine age)
  (if (and (<= 3 age) (<= age (if (eq engine :root) 25 66))) 1 0))

(defthmd s03-the-canonical-iterative-slot-busy-bit-tracks-its-active-digits
  (implies (and (natp age) (s03-typed-idle-engine-p engine idle))
    (equal (car (s03-iterative-slot-registers engine age x d idle))
           (s03-iterative-slot-busy-bit engine age)))
  :hints (("Goal"
           :in-theory (e/d (s03-iterative-slot-busy-bit s03-iterative-slot-registers s03-typed-idle-engine-p
                            s14-root-slot-state s14-root-cold s14-root-work s14-root-answer
                            s14-div-slot-state s14-div-cold s14-div-work s14-div-answer)
                           (s14-root-digits s14-div-digits s14-div-magnitude s14-div-signed-result))
           :do-not-induct t)))

(local (defthmd s03-a-canonical-iterative-engine-enters-busy-only-when-it-issues
  (implies (natp age)
    (equal (and (equal (s03-iterative-slot-busy-bit engine age) 0)
                (equal (s03-iterative-slot-busy-bit engine (1+ age)) 1))
           (equal age 2)))
  :hints (("Goal" :in-theory (enable s03-iterative-slot-busy-bit)))))

(defthmd s03-the-observer-reports-only-the-selected-iterative-engine-and-only-at-issue
  (b* ((selected (if (eq engine :root) '("core" "root" . "busy_q") '("core" "divider" . "busy_q")))
       (other (if (eq engine :root) '("core" "divider" . "busy_q") '("core" "root" . "busy_q"))))
    (implies (and (natp age) (member-eq engine '(:root :divider))
                  (equal (s260-core-pin "op" pre) (s03-iterative-opcode engine))
                  (equal (s260-core-pin "issue" pre) (if (equal age 2) 1 0))
                  (equal (s260-core-pin "multiply" pre) 0)
                  (equal (s260-pin selected pre) (s03-iterative-slot-busy-bit engine age))
                  (equal (s260-pin selected post) (s03-iterative-slot-busy-bit engine (1+ age)))
                  (equal (s260-pin other post) 0))
      (equal (s260-issued-computation pre post) (if (equal age 2) (list engine) nil))))
  :hints (("Goal"
           :use s03-a-canonical-iterative-engine-enters-busy-only-when-it-issues
           :in-theory (union-theories '(s260-issued-computation s260-engine-launch s03-iterative-opcode
                                        s03-iterative-slot-busy-bit member-equal binary-append
                                        (:e nth) (:e equal) (:e eql) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
