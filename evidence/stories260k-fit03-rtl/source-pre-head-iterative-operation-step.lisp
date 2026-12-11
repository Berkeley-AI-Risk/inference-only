(in-package "SV")
(include-book "source-pre-head-iterative-issue-only"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-iterative-clock-at-the-reference-age-evaluates-the-native-slot-edge
  (implies (and (member-eq engine '(:root :divider)) (unsigned-byte-p 7 age))
    (equal (svexlist-eval (s260-arithmetic-eqs engine)
                         (s03-iterative-slot-input-env engine words (if (equal age 2) 1 0) x d
                                                       (if (equal age 127) 1 0)))
           (if (equal engine :root) (s14-root-slot-edge age x words)
             (s14-div-slot-edge age x d words))))
  :hints (("Goal"
           :cases ((equal engine :root))
           :use ((:instance s14-slow-engine-issue-and-consume-from-the-core
                            (rst 1) (cancel 0) (busy 1) (fault 0) (op 11))
                 (:instance s14-slow-engine-issue-and-consume-from-the-core
                            (rst 1) (cancel 0) (busy 1) (fault 0) (op 9)))
           :in-theory (union-theories '(s03-iterative-slot-input-env s03-iterative-slot-input-words
                                        s14-root-slot-edge s14-div-slot-edge s14-root-edge s14-div-edge
                                        (:e s260-arithmetic-eqs) (:e s260-arithmetic-input-names) (:e strip-cars)
                                        member-equal (:e equal) (:e eql) (:e bitp) (:e unsigned-byte-p)
                                        binary-append car-cons cdr-cons nth (:e zp) (:e binary-+) return-last)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-defined-iterative-slot-age-is-a-natural-number-less-than-128
  (implies (unsigned-byte-p 7 age) (and (natp age) (< age 128)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-a-released-root-step-advances-the-mathematical-slot-with-only-the-issue-operand-fixed
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (unsigned-byte-p 7 age) (equal (car pins) 1)
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 11))
                  (s14-root-idle-inputsp iter shift remn root value fault rad)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age rad cold))
                  (implies (equal age 2) (equal (4vec-concat 45 (s03-head-contact "arg0" pre) 0) rad)))
      (and (equal (s03-iterative-pre (s260-engine-ready-path :root) env) (list (if (<= age 2) 1 0)))
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state (1+ age) rad cold)))))
  :hints (("Goal"
           :use (s03-a-defined-iterative-slot-age-is-a-natural-number-less-than-128
                 s14-root-fitted-clock-at-every-slot-age
                 (:instance s03-the-iterative-clock-at-the-reference-age-evaluates-the-native-slot-edge
                            (engine :root) (x rad) (d 0) (words (s03-iterative-engine-saved :root prior)))
                 (:instance stories260k-fit03-on-a-released-iterative-slot-only-the-issue-clock-needs-the-reference-operands
                            (engine :root) (x rad) (d 0)))
           :in-theory (union-theories '(s03-iterative-opcode member-equal (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-released-divider-step-advances-the-mathematical-slot-with-only-the-issue-operands-fixed
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (unsigned-byte-p 7 age) (equal (car pins) 1)
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 9))
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold))
                  (implies (equal age 2)
                    (and (equal (4vec-concat 64 (s03-head-contact "arg0" pre) 0) x)
                         (equal (4vec-concat 64 (s03-head-contact "arg1" pre) 0) d))))
      (and (equal (s03-iterative-pre (s260-engine-ready-path :divider) env) (list (if (<= age 2) 1 0)))
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (1+ age) x d cold)))))
  :hints (("Goal"
           :use (s03-a-defined-iterative-slot-age-is-a-natural-number-less-than-128
                 s14-div-fitted-clock-at-every-slot-age
                 (:instance s03-the-iterative-clock-at-the-reference-age-evaluates-the-native-slot-edge
                            (engine :divider) (words (s03-iterative-engine-saved :divider prior)))
                 (:instance stories260k-fit03-on-a-released-iterative-slot-only-the-issue-clock-needs-the-reference-operands
                            (engine :divider)))
           :in-theory (union-theories '(s03-iterative-opcode member-equal (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
