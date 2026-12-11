(in-package "SV")
(include-book "source-pre-head-iterative-slot-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-root-result-bus"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-divider-result-bus"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-root-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-iterative-retirement-reference-value (engine x d)
  (if (equal engine :root) (acl2::tp-value :isqrt (list (list :immediate x)))
    (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))

(local (defthmd s03-the-consumed-divider-digits-fit-the-saved-engine-words
  (implies (and (unsigned-byte-p 64 d) (posp d))
    (s14-div-wordsp (s14-div-digits 64 (s14-div-magnitude x) d)))
  :hints (("Goal"
           :use ((:instance s14-div-invariant-at-every-digit (i 64) (m (s14-div-magnitude x))))
           :in-theory (e/d (s14-div-wordsp s14-div-invariant s14-div-shift s14-div-magnitude)
                           (s14-div-digits s14-div-correct-p s14-div-prefix loghead unsigned-byte-p logext))))))

(local (defthmd s03-the-divider-is-typed-idle-after-consuming-a-defined-nonzero-division
  (implies (and (unsigned-byte-p 64 d) (posp d))
    (s03-typed-idle-engine-p :divider (s14-div-slot-state 128 x d idle)))
  :hints (("Goal"
           :use s03-the-consumed-divider-digits-fit-the-saved-engine-words
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-div-slot-state s14-div-answer s14-div-cold
                                        s14-div-idle-inputsp s14-div-wordsp nth cons-equal car-cons cdr-cons
                                        (:e equal) (:e eql) (:e <) (:e unsigned-byte-p) (:e bitp)
                                        (:e integerp) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-defined-nonzero-unsigned-divisor-is-positive
  (implies (and (unsigned-byte-p 64 d) (not (equal d 0))) (posp d))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-extended-root-value-fits-in-the-retirement-bus-word
  (implies (unsigned-byte-p 23 value)
    (equal (loghead 64 value) value))
  :hints (("Goal" :in-theory (enable acl2::loghead-identity unsigned-byte-p integer-range-p)))))

(defthmd s03-the-released-iterative-retirement-emits-the-reference-word-and-restores-typed-idle
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc 127 i j k ell pos limit))
       (other (if (equal engine :root) :divider :root)))
    (implies (and (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (member-eq engine '(:root :divider))
                  (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p engine idle)
                  (s03-typed-idle-engine-p other (s03-iterative-engine-saved other prior))
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine 127 x d idle)))
      (and (equal (s03-head-contact "store" pre) 1)
           (equal (s03-head-contact "result" pre)
                  (loghead 64 (s03-iterative-retirement-reference-value engine x d)))
           (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root next))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :cases ((equal engine :root))
           :use ((:instance s03-a-released-iterative-clock-advances-the-selected-engine-and-holds-the-other-idle-engine
                            (age 127))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin pins) (age 127))
                 (:instance s03-the-selected-root-retirement-result-bus-carries-the-zero-extended-reference-root
                            (rad x) (iter (nth 1 idle)) (shift (nth 2 idle)) (remn (nth 3 idle))
                            (root (nth 4 idle)) (value (nth 6 idle)) (fault (nth 7 idle)))
                 (:instance stories260k-fit03-the-selected-divider-retirement-result-bus-carries-the-reference-quotient-bits
                            (iter (nth 1 idle)) (neg (nth 2 idle)) (zero (nth 3 idle)) (divisor (nth 4 idle))
                            (shift (nth 5 idle)) (q (nth 6 idle)) (remn (nth 7 idle))
                            (value (nth 9 idle)) (fault (nth 10 idle)))
                 (:instance s03-the-consumed-reference-root-result-is-a-typed-idle-source-engine
                            (rad x) (cold idle))
                 s03-the-divider-is-typed-idle-after-consuming-a-defined-nonzero-division
                 s03-a-defined-nonzero-unsigned-divisor-is-positive
                 (:instance s03-the-extended-root-value-fits-in-the-retirement-bus-word
                            (value (acl2::tp-value :isqrt (list (list :immediate x))))))
           :in-theory (union-theories '(s03-iterative-slot-registers s03-iterative-opcode
                                        s03-iterative-clock-issue-operands-match-p s03-iterative-slot-operand-domain-p
                                        s03-iterative-retirement-reference-value s03-typed-idle-engine-p
                                        s14-root-idle-inputsp s14-div-idle-inputsp
                                        member-equal (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
