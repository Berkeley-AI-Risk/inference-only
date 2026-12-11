(in-package "SV")
(include-book "source-head-clear-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-slot-trace"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-released-logit-clear-observations-p (observations age row)
  (if (endp observations) t
    (and (s03-released-head-state-p (car observations) 98 age row 0)
         (s03-released-logit-clear-observations-p (cdr observations) (1+ age) row))))

(local (defun s03-follow-each-configured-clock-of-the-clear-slot (pins prior common age)
  (if (endp pins) (list prior age)
    (mv-let (next pre post) (s03-work-edge (s03-source-edge-environment prior (car pins) common))
      (declare (ignore pre post))
      (s03-follow-each-configured-clock-of-the-clear-slot (cdr pins) next common (1+ age))))))

(local (defthmd s03-a-configured-clear-clock-uses-the-observed-physical-successor
  (equal (mv-nth 0 (s03-configured-source-edge prior pins common))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal" :use ((:instance s03-work-projection-preserves-the-source-state
                                   (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-released-logit-clear-slot-writes-zero-and-preserves-every-other-row-and-lane
  (let ((out (s03-service-state-after-pins pins prior common)))
    (implies (and (natp age) (<= age 8) (equal (+ age (len pins)) 8)
                  (or (<= age 2) (equal (nth 8 (s03-physical-head-mac-registers prior)) 0))
                  (s03-released-logit-clear-observations-p (s03-head-work-observations pins prior common) age row)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 probe) (unsigned-byte-p 6 lane))
      (and (equal (s03-physical-logit-row probe out)
                  (if (and (< age 8) (equal probe row)) 0 (s03-physical-logit-row probe prior)))
           (equal (s03-physical-final-normalization-word lane out) (s03-physical-final-normalization-word lane prior)))))
  :hints (("Goal" :induct (s03-follow-each-configured-clock-of-the-clear-slot pins prior common age)
           :in-theory (e/d (s03-service-state-after-pins s03-released-logit-clear-observations-p s03-head-work-observations
                            s03-a-configured-clear-clock-uses-the-observed-physical-successor len)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge s03-released-head-state-p
                            s03-physical-logit-row s03-physical-final-normalization-word s03-physical-head-mac-registers)))
          ("Subgoal *1/2" :use ((:instance stories260k-fit03-a-released-logit-clear-issues-and-carries-zero-and-retires-it-to-the-selected-row
                                          (pins (car pins))))))
  :rule-classes nil)
