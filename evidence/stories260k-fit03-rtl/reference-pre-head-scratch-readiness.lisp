(in-package "ACL2")
(include-book "native-scratch-cold-plans/native-scratch-cold-plans" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "engine-numerical/engine-numerical" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; The common logical plan includes the final greedy reduction. Only the
; prefix shared with the sampled engine uses this scratch-readiness relation.
(defund s03-reference-scratch-plan-ready-p (plan index marks)
  (if (endp plan) (equal index 0)
    (let* ((block (car plan))
           (count (tp-count block))
           (suffix (s14-cold-block (- count index) block marks)))
      (and (m5d-positive-blocks plan) (natp index) (< index count)
           (car suffix) (car (s14-cold-plan (cdr plan) (cdr suffix)))))))

(local (defthmd s03-a-whole-checked-plan-starts-with-a-ready-first-instruction
  (implies (m5d-positive-blocks plan)
    (iff (s03-reference-scratch-plan-ready-p plan 0 marks) (car (s14-cold-plan plan marks))))
  :hints (("Goal"
           :cases ((consp plan))
           :expand ((s14-cold-plan plan marks) (s14-cold-plan nil marks) (m5d-positive-blocks plan))
           :in-theory (e/d (s03-reference-scratch-plan-ready-p)
                           (tp-count s14-cold-block s14-cold-plan m5d-positive-blocks))))))

(defthm stories260k-fit03-every-accepted-original-suffix-plan-starts-with-no-scratch-definitions-required
  (implies (and (natp start) (posp count) (<= (+ start count) 128))
    (s03-reference-scratch-plan-ready-p (tp-plan start count) 0 nil))
  :hints (("Goal"
           :use (s14-every-nonempty-original-plan-reads-ordinary-scratch-only-after-it-writes-it
                 (:instance m5d-generated-plan-contains-only-live-blocks (pos start) (n count))
                 (:instance s03-a-whole-checked-plan-starts-with-a-ready-first-instruction
                            (plan (tp-plan start count)) (marks nil)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-a-positive-reference-block-suffix-checks-its-first-reads-and-marks-its-first-store
  (let ((decoded (tp-decode block (- (tp-count block) left))))
    (implies (posp left)
      (equal (s14-cold-block left block marks)
             (and (s14-ready-scratch-args (cddar decoded) (cadr decoded) marks)
                  (s14-cold-block (1- left) block (s14-marks-after-instruction decoded marks))))))
  :hints (("Goal"
           :expand ((s14-cold-block left block marks))
           :in-theory (e/d (s14-marks-after-instruction)
                           (s14-cold-block tp-decode tp-count s14-outside-scratch tp-address s14-mark-word
                            s14-ready-scratch-args))))))

(defthm stories260k-fit03-the-ready-running-reference-suffix-has-defined-sources-for-the-decoded-instruction
  (let ((decoded (tp-decode (car plan) index)))
    (implies (and (consp plan) (s03-reference-scratch-plan-ready-p plan index marks))
      (s14-ready-scratch-args (cddar decoded) (cadr decoded) marks)))
  :hints (("Goal"
           :use ((:instance s03-a-positive-reference-block-suffix-checks-its-first-reads-and-marks-its-first-store
                            (left (- (tp-count (car plan)) index)) (block (car plan))))
           :in-theory (e/d (s03-reference-scratch-plan-ready-p)
                           (s14-cold-block s14-cold-plan tp-count tp-decode m5d-positive-blocks
                            s14-mark-word s14-ready-scratch-args s14-outside-scratch tp-address))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-retiring-an-instruction-within-a-block-keeps-the-rest-of-the-block-ready
  (let ((decoded (tp-decode (car plan) index)))
    (implies (and (consp plan) (s03-reference-scratch-plan-ready-p plan index marks)
                  (not (equal (+ 1 index) (tp-count (car plan)))))
      (s03-reference-scratch-plan-ready-p plan (+ 1 index) (s14-marks-after-instruction decoded marks))))
  :hints (("Goal"
           :use ((:instance s03-a-positive-reference-block-suffix-checks-its-first-reads-and-marks-its-first-store
                            (left (- (tp-count (car plan)) index)) (block (car plan))))
           :in-theory (e/d (s03-reference-scratch-plan-ready-p)
                           (s14-marks-after-instruction s14-cold-block s14-cold-plan m5d-positive-blocks
                            tp-count tp-decode s14-ready-scratch-args))
           :do-not-induct t))))

(local (defthmd s03-retiring-the-last-instruction-of-a-ready-block-prepares-the-next-block
  (let ((decoded (tp-decode (car plan) index)))
    (implies (and (consp plan) (s03-reference-scratch-plan-ready-p plan index marks)
                  (equal (+ 1 index) (tp-count (car plan))))
      (s03-reference-scratch-plan-ready-p (cdr plan) 0 (s14-marks-after-instruction decoded marks))))
  :hints (("Goal"
           :use ((:instance s03-a-positive-reference-block-suffix-checks-its-first-reads-and-marks-its-first-store
                            (left 1) (block (car plan)))
                 (:instance s03-a-whole-checked-plan-starts-with-a-ready-first-instruction
                            (plan (cdr plan)) (marks (s14-marks-after-instruction (tp-decode (car plan) index) marks))))
           :expand ((m5d-positive-blocks plan)
                    (s14-cold-block 0 (car plan) (s14-marks-after-instruction (tp-decode (car plan) index) marks)))
           :in-theory (e/d (s03-reference-scratch-plan-ready-p)
                           (s14-marks-after-instruction s14-cold-block s14-cold-plan tp-count tp-decode
                            s14-ready-scratch-args m5d-positive-blocks))
           :do-not-induct t))))

(defthm stories260k-fit03-marking-the-reference-store-preserves-scratch-readiness-at-either-cursor-successor
  (let* ((next-index (+ 1 index))
         (end-block (equal next-index (tp-count (car plan))))
         (decoded (tp-decode (car plan) index)))
    (implies (and (consp plan) (s03-reference-scratch-plan-ready-p plan index marks))
      (s03-reference-scratch-plan-ready-p (if end-block (cdr plan) plan) (if end-block 0 next-index)
        (s14-marks-after-instruction decoded marks))))
  :hints (("Goal"
           :use (s03-retiring-an-instruction-within-a-block-keeps-the-rest-of-the-block-ready
                 s03-retiring-the-last-instruction-of-a-ready-block-prepares-the-next-block)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
