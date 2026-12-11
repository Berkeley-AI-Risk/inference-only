(in-package "SV")
(include-book "source-pre-head-iterative-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-engine-response"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd s03-the-iterative-response-expressions-are-the-ready-wire-and-the-saved-response
  (implies (member-eq engine '(:root :divider))
    (equal (s03-iterative-low-equations (s03-iterative-response-port-paths engine))
           (append (s03-iterative-low-equations (s260-engine-ready-path engine))
                   (nthcdr (if (equal engine :root) 5 8)
                           (s03-iterative-low-equations (s260-engine-all-paths engine))))))
  :hints (("Goal" :cases ((equal engine :root))
           :in-theory (union-theories '(member-equal (:e equal) (:e s03-iterative-low-equations)
                                        (:e s03-iterative-response-port-paths) (:e s260-engine-ready-path)
                                        (:e s260-engine-all-paths) (:e nthcdr) (:e binary-append))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-iterative-response-values-are-a-suffix-of-the-saved-register-words
  (equal (svexlist-eval (nthcdr count terms) env)
         (nthcdr count (svexlist-eval terms env)))
  :hints (("Goal" :induct (nthcdr count terms) :in-theory (enable nthcdr svexlist-eval)))))

(local (defthmd s03-the-ready-observation-is-one-word-for-each-iterative-unit
  (implies (member-eq engine '(:root :divider))
    (equal (s03-iterative-pre (s260-engine-ready-path engine) env)
           (list (car (s03-iterative-pre (s260-engine-ready-path engine) env)))))
  :hints (("Goal" :cases ((equal engine :root))
           :in-theory (union-theories '(member-equal s03-iterative-pre (:e equal)
                                        (:e s03-iterative-low-equations) (:e s260-engine-ready-path)
                                        svexlist-eval-of-cons svexlist-eval-when-atom-cheap car-cons)
                                      (theory 'minimal-theory))))))

(defthmd s03-the-parent-result-valid-word-and-fault-are-the-saved-child-response-fields
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-eq engine '(:root :divider)) (equal (car pins) 1))
      (equal (cdr (s03-measured-paths (s03-core-iterative-return-paths engine) pre))
             (nthcdr (if (equal engine :root) 5 8) (s03-iterative-engine-saved engine prior)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                 s03-the-iterative-response-expressions-are-the-ready-wire-and-the-saved-response
                 (:instance s03-the-ready-observation-is-one-word-for-each-iterative-unit
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-iterative-response-values-are-a-suffix-of-the-saved-register-words
                            (count (if (equal engine :root) 5 8))
                            (terms (s03-iterative-low-equations (s260-engine-all-paths engine)))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-the-measured-core-divider-and-root-responses-are-the-actual-child-engine-outputs
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-iterative-pre svexlist-eval-of-append member-equal (:e equal)
                                        binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-the-released-root-retirement-exposes-the-fresh-integer-root-and-no-fault
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (before (s14-root-slot-state 127 rad (s14-root-cold iter shift remn root value fault))))
    (implies (and (equal (car pins) 1) (s14-root-idle-inputsp iter shift remn root value fault rad)
                  (equal (s03-iterative-engine-saved :root prior) before))
      (equal (cdr (s03-measured-paths (s03-core-iterative-return-paths :root) pre))
             (list 1 (acl2::tp-value :isqrt (list (list :immediate rad))) 0))))
  :hints (("Goal"
           :use ((:instance s03-the-parent-result-valid-word-and-fault-are-the-saved-child-response-fields (engine :root))
                 (:instance s14-root-every-physical-prefix-of-the-slot (edges 127) (age 0))
                 s14-root-returns-m1-before-consume-and-retires-on-the-last-clock)
           :in-theory (union-theories '(s14-root-slot-state s14-root-answer nth nthcdr
                                        (:e equal) (:e <) (:e natp) (:e nfix) (:e zp) (:e binary-+)
                                        member-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-released-divider-retirement-exposes-the-fresh-rounded-quotient-for-a-nonzero-divisor
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (before (s14-div-slot-state 127 x d (s14-div-cold iter neg zero divisor shift q remn value fault)))
       (observed (cdr (s03-measured-paths (s03-core-iterative-return-paths :divider) pre))))
    (implies (and (equal (car pins) 1) (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (not (equal d 0)) (equal (s03-iterative-engine-saved :divider prior) before))
      (and (equal (car observed) 1) (equal (nth 2 observed) 0)
           (equal (logext 64 (nth 1 observed))
                  (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
  :hints (("Goal"
           :use ((:instance s03-the-parent-result-valid-word-and-fault-are-the-saved-child-response-fields (engine :divider))
                 (:instance s14-div-every-physical-prefix-of-the-slot (edges 127) (age 0))
                 s14-divider-returns-the-rounded-m1-integer-or-zero-divisor-fault)
           :in-theory (union-theories '(s14-div-slot-state s14-div-answer acl2::nth-of-nthcdr acl2::car-of-nthcdr
                                        (:e equal) (:e eql) (:e <) (:e natp) (:e nfix) (:e zp) (:e binary-+)
                                        member-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
