(in-package "ACL2")
(include-book "reference-sampled-head-logit-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-pre-head-scratch-readiness"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (defthmd s03-writing-a-logit-mark-preserves-all-normalized-lane-marks
  (implies (and (natp row) (natp lane))
    (equal (s14-word-defined (list :n lane) (s14-mark-word (list :logit row) marks))
           (s14-word-defined (list :n lane) marks)))
  :hints (("Goal"
           :use ((:instance s14-exact-definition-after-a-cold-shadow-store (a (list :n lane)) (b (list :logit row))))
           :in-theory (e/d (s14-cold-group) (s14-mark-word s14-word-defined))
           :do-not-induct t))))

(local (defthm s03-the-head-block-index-is-unchanged-for-a-single-instruction
  (implies (integerp index)
    (and (equal (floor index 1) index) (equal (mod index 1) 0)))
  :hints (("Goal" :in-theory (enable floor mod)))))

(local (defthmd s03-an-index-under-64-has-row-zero-and-column-equal-to-the-index
  (implies (and (natp index) (< index 64))
    (and (equal (floor index 64) 0) (equal (mod index 64) index)))
  :hints (("Goal" :in-theory (enable floor mod)))))

(local (defthmd s03-the-next-logit-clear-readiness-clock-only-marks-its-logit-row
  (implies (and (posp left) (<= left 512))
    (equal (s14-cold-block left (s03-reference-head-clear-block pos) marks)
           (s14-cold-block (1- left) (s03-reference-head-clear-block pos)
             (s14-mark-word (list :logit (- 512 left)) marks))))
  :hints (("Goal"
           :expand ((s14-cold-block left (list '(512) '((:copy (:logit i) 0)) 0 pos) marks))
           :in-theory (e/d (s03-reference-head-clear-block tp-head tp-rms tp-block tp-count tp-product
                            tp-decode tp-loop-env tp-address tp-index tp-indices tp-get s14-ready-scratch-args s14-outside-scratch)
                           (s14-cold-block s14-mark-word s14-word-defined mod floor))
           :do-not-induct t))))

(local (defun s03-induct-over-the-logit-clear-marks (left marks)
  (if (zp left) marks
    (s03-induct-over-the-logit-clear-marks (1- left) (s14-mark-word (list :logit (- 512 left)) marks)))))

(local (defthmd s03-the-logit-clear-readiness-scan-does-not-establish-an-unmarked-normalized-lane
  (implies (and (natp left) (<= left 512) (natp lane))
    (and (car (s14-cold-block left (s03-reference-head-clear-block pos) marks))
         (equal (s14-word-defined (list :n lane) (cdr (s14-cold-block left (s03-reference-head-clear-block pos) marks)))
                (s14-word-defined (list :n lane) marks))))
  :hints (("Goal"
           :induct (s03-induct-over-the-logit-clear-marks left marks)
           :expand ((s14-cold-block 0 (s03-reference-head-clear-block pos) marks))
           :in-theory (e/d (s03-the-next-logit-clear-readiness-clock-only-marks-its-logit-row
                            s03-writing-a-logit-mark-preserves-all-normalized-lane-marks)
                           (s14-cold-block s03-reference-head-clear-block s14-mark-word s14-word-defined))))))

(local (defthmd s03-the-first-logit-row-readiness-uses-its-normalized-lane-and-marks-only-the-logit
  (implies (and (posp left) (<= left 32768) (> left 32704))
    (equal (s14-cold-block left (s03-reference-head-logit-block pos) marks)
           (and (s14-word-defined '(:logit 0) marks)
                (s14-word-defined (list :n (- 32768 left)) marks)
                (s14-cold-block (1- left) (s03-reference-head-logit-block pos)
                                (s14-mark-word '(:logit 0) marks)))))
  :hints (("Goal"
           :use ((:instance s03-an-index-under-64-has-row-zero-and-column-equal-to-the-index
                            (index (- 32768 left))))
           :expand ((s14-cold-block left
                        (list '(512 64) '((:mac (:logit i) (:logit i) (:rom :emb 0 i j) (:n j))) 0 pos)
                        marks))
           :in-theory (e/d (s03-reference-head-logit-block tp-head tp-rms tp-block tp-count tp-product
                            tp-decode tp-loop-env tp-address tp-index tp-indices tp-get s14-ready-scratch-args s14-outside-scratch)
                           (s14-cold-block s14-mark-word s14-word-defined mod floor))
           :do-not-induct t))))

(local (defun s03-induct-over-ready-first-logit-lanes (left marks)
  (if (<= (nfix left) 32704) marks
    (s03-induct-over-ready-first-logit-lanes (1- left) (s14-mark-word '(:logit 0) marks)))))

(local (defthmd s03-a-ready-first-row-needs-each-remaining-normalized-lane
  (implies (and (natp left) (<= left 32768) (natp lane) (< lane 64) (<= (- 32768 left) lane)
                (car (s14-cold-block left (s03-reference-head-logit-block pos) marks)))
    (s14-word-defined (list :n lane) marks))
  :hints (("Goal"
           :induct (s03-induct-over-ready-first-logit-lanes left marks)
           :in-theory (e/d (s03-the-first-logit-row-readiness-uses-its-normalized-lane-and-marks-only-the-logit
                            s03-writing-a-logit-mark-preserves-all-normalized-lane-marks)
                           (s14-cold-block s03-reference-head-logit-block s14-mark-word s14-word-defined)))
          ("Subgoal *1/2" :cases ((equal lane (- 32768 left)))))))

(defthmd stories260k-fit03-the-ready-logit-clear-and-mac-plan-requires-every-normalized-input-lane-to-be-defined
  (implies (and (unsigned-byte-p 6 lane)
                (s03-reference-scratch-plan-ready-p
                  (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)) 0 marks))
    (s14-word-defined (list :n lane) marks))
  :hints (("Goal"
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule (index 0))
                 (:instance s03-the-logit-clear-readiness-scan-does-not-establish-an-unmarked-normalized-lane (left 512))
                 (:instance s03-a-ready-first-row-needs-each-remaining-normalized-lane
                            (left 32768) (marks (cdr (s14-cold-block 512 (s03-reference-head-clear-block pos) marks)))))
           :expand ((:free (after) (s14-cold-plan (list (s03-reference-head-logit-block pos)) after)))
           :in-theory (e/d (s03-reference-scratch-plan-ready-p unsigned-byte-p integer-range-p)
                           (s14-cold-block s14-cold-plan s03-reference-head-clear-block s03-reference-head-logit-block
                            s14-mark-word s14-word-defined tp-count))
           :do-not-induct t)))
