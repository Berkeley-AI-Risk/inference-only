(in-package "ACL2")
(include-book "logical-bank-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "swiglu-layer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun s14-m1-layer-state (n ell pos ram rom tape)
  (tp-run-plan (take n (tp-layer ell pos)) ram rom tape))
(defthmd s14-feedforward-plan-cuts
  (let ((layer (tp-layer ell pos)))
   (and (equal (take 35 layer) (append (take 32 layer) (tp-project :w1 :n :gate 172 64 512 ell pos)))
        (equal (take 38 layer) (append (take 35 layer) (tp-project :w3 :n :up 172 64 512 ell pos)))
        (equal (take 39 layer) (append (take 38 layer) (list (s14-swiglu-block ell pos)))))))
(defthmd s14-feedforward-projections-and-gate-execute-in-order
 (and (equal (s14-m1-layer-state 35 ell pos ram rom tape)
              (tp-run-plan (tp-project :w1 :n :gate 172 64 512 ell pos) (s14-m1-layer-state 32 ell pos ram rom tape) rom tape))
      (equal (s14-m1-layer-state 38 ell pos ram rom tape)
              (tp-run-plan (tp-project :w3 :n :up 172 64 512 ell pos) (s14-m1-layer-state 35 ell pos ram rom tape) rom tape))
      (equal (s14-m1-layer-state 39 ell pos ram rom tape)
              (tp-run-block (tp-count (s14-swiglu-block ell pos)) (s14-swiglu-block ell pos)
                            (s14-m1-layer-state 38 ell pos ram rom tape) rom tape)))
 :hints (("Goal" :in-theory (e/d (s14-m1-layer-state s14-feedforward-plan-cuts s14-splitting-a-reference-plan-preserves-execution tp-run-plan)
                    (tp-layer tp-project s14-swiglu-block tp-run-block tp-count take append s14-reference-span-is-the-m1-block-suffix))
                 :do-not-induct t)))
(defthm s14-up-projection-preserves-gate
 (s14-plan-does-not-write-bank (tp-project :w3 :n :up 172 64 512 ell pos) :gate)
 :hints (("Goal" :in-theory (enable tp-project tp-block s14-plan-does-not-write-bank s14-body-does-not-write-bank))))
(defthmd s14-actual-swiglu-inputs-are-a16-after-both-projections
 (implies (and (natp i) (< i 172) (natp ell))
 (let ((before (s14-m1-layer-state 38 ell pos ram rom tape)))
   (and (signed-byte-p 16 (tp-read (list :gate i) before rom tape))
        (signed-byte-p 16 (tp-read (list :up i) before rom tape)))))
 :hints (("Goal" :use (s14-feedforward-projections-and-gate-execute-in-order
     (:instance s14-complete-real-m1-projection-produces-saturated-dot (q i) (w :w1) (src :n) (dst :gate)
               (rows 172) (cols 64) (div 512) (ram (s14-m1-layer-state 32 ell pos ram rom tape)))
     (:instance s14-complete-real-m1-projection-produces-saturated-dot (q i) (w :w3) (src :n) (dst :up)
               (rows 172) (cols 64) (div 512) (ram (s14-m1-layer-state 35 ell pos ram rom tape))))
    :in-theory (e/d (s14-any-unwritten-array-survives-a-real-m1-plan) (tp-read tp-run-plan tp-project
                       s14-m1-layer-state s14-plan-does-not-write-bank signed-byte-p s14-project-terms
                       s14-dot-scan s14-dot-inputsp s14-saturated-ratio s14-reference-span-is-the-m1-block-suffix s14-swiglu-block tp-run-block tp-count))
      :do-not-induct t)))
(defun s14-reached-swiglu-row (i ell pos ram rom tape)
 (s14-reference-span (* 9 i) 0 (s14-swiglu-block ell pos) (s14-m1-layer-state 38 ell pos ram rom tape) rom tape))
(defthm s14-swiglu-reads-a16-for-every-row-and-leaves-w2-only-a16-inputs
 (implies (and (natp i) (< i 172) (natp ell))
  (let ((row (s14-reached-swiglu-row i ell pos ram rom tape)) (w2 (s14-m1-layer-state 39 ell pos ram rom tape)))
   (and (signed-byte-p 16 (tp-read (list :gate i) row rom tape))
        (signed-byte-p 16 (tp-read (list :up i) row rom tape))
        (signed-byte-p 16 (tp-read (list :gate i) w2 rom tape)))))
 :hints (("Goal" :use (s14-actual-swiglu-inputs-are-a16-after-both-projections s14-feedforward-projections-and-gate-execute-in-order
    (:instance s14-complete-swiglu-row-order-refines-real-reference-span (n i) (i 0)
               (ram (s14-m1-layer-state 38 ell pos ram rom tape)))
    (:instance s14-complete-swiglu-rows-update-exactly-their-own-gates (n i) (i 0) (q i) (ram (s14-m1-layer-state 38 ell pos ram rom tape)))
    (:instance s14-real-swiglu-layer-returns-all-172-saturated-activations (q i) (ram (s14-m1-layer-state 38 ell pos ram rom tape))))
  :in-theory (e/d (s14-reached-swiglu-row) (s14-m1-layer-state tp-read tp-run-block tp-count tp-run-plan tp-project
           s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-run-swiglu-rows s14-swiglu-block
           s14-swiglu-exp s14-swiglu-exp-from-rom s14-complete-swiglu-value signed-byte-p)) :do-not-induct t)) :rule-classes nil)
