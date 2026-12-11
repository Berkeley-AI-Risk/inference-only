(in-package "ACL2")
(include-book "reference-pre-head-scratch-readiness"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-normalization-cache-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-final-square-reference-block (pos)
  (tp-block '(64) '((:mac (:ss) (:ss) (:x i) (:x i))) 0 pos))

(local (defthmd s03-a-square-block-cold-check-needs-the-next-activation-at-its-own-lane
  (implies (and (posp left) (<= left 64))
    (equal (s14-cold-block left (s03-final-square-reference-block pos) marks)
           (and (s14-word-defined '(:ss) marks)
                (s14-word-defined (list :x (- 64 left)) marks)
                (s14-cold-block (1- left) (s03-final-square-reference-block pos)
                                (s14-mark-word '(:ss) marks)))))
  :hints (("Goal"
           :expand ((s14-cold-block left
                                      (list '(64) '((:mac (:ss) (:ss) (:x i) (:x i))) 0 pos)
                                      marks))
           :in-theory (e/d (s03-final-square-reference-block tp-block tp-count tp-product tp-decode
                            tp-loop-env tp-address tp-index tp-indices tp-get
                            s14-ready-scratch-args s14-outside-scratch)
                           (s14-cold-block s14-mark-word s14-word-defined))
           :do-not-induct t))))

(local (defun s03-induct-over-final-square-checks (left marks)
  (if (zp left) marks
    (s03-induct-over-final-square-checks (1- left) (s14-mark-word '(:ss) marks)))))

(local (defthmd s03-marking-the-reference-square-sum-leaves-each-activation-definition-unchanged
  (implies (natp lane)
    (equal (s14-word-defined (list :x lane) (s14-mark-word '(:ss) marks))
           (s14-word-defined (list :x lane) marks)))
  :hints (("Goal"
           :use ((:instance s14-exact-definition-after-a-cold-shadow-store
                            (a (list :x lane)) (b '(:ss))))
           :in-theory (e/d (s14-cold-group) (s14-mark-word s14-word-defined))
           :do-not-induct t))))

(local (defthmd s03-the-remaining-square-readiness-check-implies-each-remaining-activation-mark
  (implies (and (natp left) (<= left 64) (natp lane) (< lane 64) (<= (- 64 left) lane)
                (car (s14-cold-block left (s03-final-square-reference-block pos) marks)))
    (s14-word-defined (list :x lane) marks))
  :hints (("Goal"
           :induct (s03-induct-over-final-square-checks left marks)
           :in-theory (e/d (s03-a-square-block-cold-check-needs-the-next-activation-at-its-own-lane
                            s03-marking-the-reference-square-sum-leaves-each-activation-definition-unchanged)
                           (s14-cold-block s14-mark-word s14-word-defined s03-final-square-reference-block)))
          ("Subgoal *1/2" :cases ((equal lane (- 64 left)))))))

(local (defthmd s03-the-first-two-blocks-of-the-final-plan-are-the-sum-reset-and-square-scan
  (equal (take 2 (m5d-remaining-plan 90 0 pos pos))
         (list (tp-block nil '((:copy (:ss) 0)) 0 pos)
               (s03-final-square-reference-block pos)))
  :hints (("Goal"
           :in-theory (e/d (m5d-remaining-plan m5d-after-region m5d-local-blocks
                            m5d-region-blocks m5d-source-region tp-head tp-rms
                            s03-final-square-reference-block tp-block take)
                           (tp-layer m5d-prefix-blocks))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-ready-plan-starting-with-final-normalization-requires-every-activation-mark
  (implies (and (unsigned-byte-p 6 lane)
                (s03-reference-scratch-plan-ready-p
                  (list* (tp-block nil '((:copy (:ss) 0)) 0 pos)
                         (s03-final-square-reference-block pos) rest) 0 marks))
    (s14-word-defined (list :x lane) marks))
  :hints (("Goal"
           :use ((:instance s03-the-remaining-square-readiness-check-implies-each-remaining-activation-mark
                            (left 64) (marks (s14-mark-word '(:ss) marks)))
                 s03-marking-the-reference-square-sum-leaves-each-activation-definition-unchanged)
           :expand ((s14-cold-block 1 (list nil '((:copy (:ss) 0)) 0 pos) marks)
                    (:free (m) (s14-cold-block 0 (list nil '((:copy (:ss) 0)) 0 pos) m))
                    (:free (m) (s14-cold-plan (cons (list '(64) '((:mac (:ss) (:ss) (:x i) (:x i))) 0 pos) rest) m)))
           :in-theory (e/d (s03-reference-scratch-plan-ready-p s03-final-square-reference-block
                            tp-block tp-count tp-product tp-decode tp-address tp-index
                            s14-ready-scratch-args s14-outside-scratch unsigned-byte-p integer-range-p)
                           (s14-cold-block s14-cold-plan s14-word-defined s14-mark-word))
           :do-not-induct t)))

(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd stories260k-fit03-the-ready-final-normalization-plan-requires-every-activation-mark
  (implies (and (unsigned-byte-p 6 lane)
                (s03-reference-scratch-plan-ready-p (m5d-remaining-plan 90 0 pos pos) 0 marks))
    (s14-word-defined (list :x lane) marks))
  :hints (("Goal"
           :use (s03-the-first-two-blocks-of-the-final-plan-are-the-sum-reset-and-square-scan
                 (:instance stories260k-fit03-a-ready-plan-starting-with-final-normalization-requires-every-activation-mark
                            (rest (nthcdr 2 (m5d-remaining-plan 90 0 pos pos))))
                 (:instance append-of-take-and-nthcdr (n 2) (x (m5d-remaining-plan 90 0 pos pos))))
           :in-theory (e/d (take) (s03-reference-scratch-plan-ready-p m5d-remaining-plan
                                   s03-final-square-reference-block tp-block append-of-take-and-nthcdr))
           :do-not-induct t)))
