(in-package "SV")

(include-book "source-record-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observer-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "engine-history/engine-history" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s260-reference-tx-pins (pins edge rom ref)
  (if (endp pins) nil
    (b* (((mv next & &) (acl2::tp-cycle (car pins) edge rom ref)))
      (cons (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx next))))
            (s260-reference-tx-pins (cdr pins) (1+ edge) rom next)))))
(defun s260-reference-effects-match (pins records edge rom ref)
  (if (endp pins) (null records)
    (b* (((mv next effects &) (acl2::tp-cycle (car pins) edge rom ref)))
      (and (consp records)
           (acl2::tp-v2-effects-okp effects (cadar records))
           (s260-reference-effects-match (cdr pins) (cdr records) (1+ edge) rom next)))))
(defthmd s260-v2-records-split
  (implies (s260-record-shape-p records)
    (equal (acl2::tp-v2-matches pins records edge rom ref)
           (and (equal (s260-record-tx-pins records) (s260-reference-tx-pins pins edge rom ref))
                (s260-reference-effects-match pins records edge rom ref)
                (acl2::m5d-reference-history-commits-fresh-p pins edge rom ref))))
  :hints (("Goal" :induct (s260-reference-effects-match pins records edge rom ref)
           :in-theory (union-theories '(s260-reference-effects-match s260-reference-tx-pins s260-record-tx-pins
               s260-record-shape-p acl2::m5d-reference-history-commits-fresh-p acl2::tp-v2-matches
               endp atom cons-equal car-cons cdr-cons (:e consp) (:e endp)) (theory 'minimal-theory)))))
(defthmd s260-record-suffix-pins
  (implies (consp rs) (equal (s260-record-tx-pins (cdr rs)) (cdr (s260-record-tx-pins rs))))
  :hints (("Goal" :expand ((s260-record-tx-pins rs)))))
(defthmd s260-cdr-of-shaped-records
  (implies (s260-record-shape-p rs) (s260-record-shape-p (cdr rs)))
  :hints (("Goal" :expand ((s260-record-shape-p rs)))))
(defthmd s260-compulsory-trace-is-nonempty
  (consp (s260-observed-from-reset history powerup))
  :hints (("Goal" :expand ((:free (prior fixed) (s260-observed-trace (cons '(0 1) history) prior fixed 0 nil)))
           :in-theory (union-theories '(s260-observed-from-reset endp atom (:e consp)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-post-reset-v2-reduces-to-physical-tx-and-ordered-effects
  (b* ((observed (s260-observed-from-reset history powerup)) (suffix (cdr observed))
       (initial (acl2::tp-reset)))
    (equal (and (consp observed) (equal (car observed) '(((:uart-tx . 1)) ((:reset))))
                (acl2::tp-v2-matches history suffix 1 rom initial))
           (and (equal (cdr (s260-driven-tx-pins (s260-tx-line (s260-configured-run-from-reset history powerup))))
                       (s260-reference-tx-pins history 1 rom initial))
                (s260-reference-effects-match history suffix 1 rom initial))))
  :hints (("Goal" :use (s260-compulsory-trace-is-nonempty
                stories260k-rtl-first-record-from-the-configured-source-is-the-compulsory-v2-reset
                stories260k-rtl-every-v2-record-carries-the-tx-pad-from-its-own-source-edge
                (:instance s260-cdr-of-shaped-records (rs (s260-observed-from-reset history powerup)))
                (:instance s260-record-suffix-pins (rs (s260-observed-from-reset history powerup)))
                (:instance s260-v2-records-split (pins history) (records (cdr (s260-observed-from-reset history powerup)))
                           (edge 1) (ref (acl2::tp-reset)))
                (:instance acl2::m5d-all-service-commits-from-reset-are-fresh-greedy (acl2::history history) (acl2::rom rom)))
           :in-theory (union-theories (quote ((:type-prescription acl2::m5d-reference-history-commits-fresh-p) (:type-prescription s260-reference-effects-match) (:type-prescription acl2::tp-v2-matches))) (theory (quote minimal-theory)))))
  :rule-classes nil)
