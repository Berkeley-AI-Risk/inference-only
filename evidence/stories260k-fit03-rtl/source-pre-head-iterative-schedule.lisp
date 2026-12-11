(in-package "SV")
(include-book "source-pre-head-iterative-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "root-history/root-history" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "divider-history/divider-history" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-root-iterative-slot-edge-evaluates-at-its-release-request-and-consume-ports
  (implies (unsigned-byte-p 7 age)
    (equal (s14-root-slot-edge age rad state-words)
           (svexlist-eval *s14-root-exprs*
             (pairlis$ (s260-arithmetic-input-names :root)
               (append (list 1 0 (if (equal age 2) 1 0) rad (if (equal age 127) 1 0)) state-words)))))
  :hints (("Goal"
           :use ((:instance s14-slow-engine-issue-and-consume-from-the-core
                            (rst 1) (cancel 0) (busy 1) (fault 0) (op 11)))
           :in-theory (union-theories '(s14-root-slot-edge s14-root-edge
                                        (:e s260-arithmetic-input-names) (:e strip-cars)
                                        (:e equal) (:e bitp) (:e unsigned-byte-p) (:e binary-+)
                                        binary-append car-cons cdr-cons nth (:e zp) (:e eql) return-last)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-divider-iterative-slot-edge-evaluates-at-its-release-request-and-consume-ports
  (implies (unsigned-byte-p 7 age)
    (equal (s14-div-slot-edge age x d state-words)
           (svexlist-eval *s14-div-exprs*
             (pairlis$ (s260-arithmetic-input-names :divider)
               (append (list 1 0 (if (equal age 2) 1 0) x d (if (equal age 127) 1 0)) state-words)))))
  :hints (("Goal"
           :use ((:instance s14-slow-engine-issue-and-consume-from-the-core
                            (rst 1) (cancel 0) (busy 1) (fault 0) (op 9)))
           :in-theory (union-theories '(s14-div-slot-edge s14-div-edge
                                        (:e s260-arithmetic-input-names) (:e strip-cars)
                                        (:e equal) (:e bitp) (:e unsigned-byte-p) (:e binary-+)
                                        binary-append car-cons cdr-cons nth (:e zp) (:e eql) return-last)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-iterative-slot-age-is-natural-and-below-128
  (implies (unsigned-byte-p 7 age) (and (natp age) (< age 128)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-the-released-square-root-registers-advance-the-reference-slot-at-every-age
  (b* ((env (s03-source-edge-environment prior pins common))
       (next (mv-nth 0 (s03-work-edge env)))
       (cold (s14-root-cold iter shift remn root value fault))
       (state-words (s14-root-slot-state age rad cold)))
    (implies (and (equal (car pins) 1) (unsigned-byte-p 7 age)
                  (s14-root-idle-inputsp iter shift remn root value fault rad)
                  (equal (s03-iterative-engine-saved :root prior) state-words)
                  (equal (s03-iterative-pre (s260-engine-input-paths :root) env)
                         (append (list 1 0 (if (equal age 2) 1 0) rad (if (equal age 127) 1 0)) state-words)))
      (and (equal (s03-iterative-pre (s260-engine-ready-path :root) env)
                  (list (if (<= age 2) 1 0)))
           (equal (s03-iterative-engine-saved :root next)
                  (s14-root-slot-state (1+ age) rad cold)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (engine :root))
                 (:instance s03-root-iterative-slot-edge-evaluates-at-its-release-request-and-consume-ports
                            (state-words (s14-root-slot-state age rad (s14-root-cold iter shift remn root value fault))))
                 s03-an-iterative-slot-age-is-natural-and-below-128
                 s14-root-fitted-clock-at-every-slot-age)
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-when-atom-cheap
                                        car-cons cdr-cons cons-equal member-equal
                                        (:e s260-arithmetic-eqs) (:e equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-released-divider-registers-advance-the-reference-slot-at-every-age
  (b* ((env (s03-source-edge-environment prior pins common))
       (next (mv-nth 0 (s03-work-edge env)))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (state-words (s14-div-slot-state age x d cold)))
    (implies (and (equal (car pins) 1) (unsigned-byte-p 7 age)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (equal (s03-iterative-engine-saved :divider prior) state-words)
                  (equal (s03-iterative-pre (s260-engine-input-paths :divider) env)
                         (append (list 1 0 (if (equal age 2) 1 0) x d (if (equal age 127) 1 0)) state-words)))
      (and (equal (s03-iterative-pre (s260-engine-ready-path :divider) env)
                  (list (if (<= age 2) 1 0)))
           (equal (s03-iterative-engine-saved :divider next)
                  (s14-div-slot-state (1+ age) x d cold)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (engine :divider))
                 (:instance s03-divider-iterative-slot-edge-evaluates-at-its-release-request-and-consume-ports
                            (state-words (s14-div-slot-state age x d (s14-div-cold iter neg zero divisor shift q remn value fault))))
                 s03-an-iterative-slot-age-is-natural-and-below-128
                 s14-div-fitted-clock-at-every-slot-age)
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-when-atom-cheap
                                        car-cons cdr-cons cons-equal member-equal
                                        (:e s260-arithmetic-eqs) (:e equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
