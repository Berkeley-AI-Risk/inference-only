(in-package "SV")
(include-book "source-head-contact-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-fault-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-score-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s03-observed-score-index-paths* '("score_write" "score_index"))
(defconst *s03-score-index-inputs* '("store" "pc" "jj" "ii"))
(defconst *s03-score-index-input-paths* (s260-child-paths '("core") *s03-score-index-inputs*))
(defconst *s03-score-index-expressions* (take 2 *s03-score-port-expressions*))

(local (defthmd s03-exact-score-index-cut-checks-the-two-physical-outputs
  (s03-pre-probe-cut-p *s03-score-index-inputs* *s03-score-index-input-paths*
                       *s03-observed-score-index-paths* *s03-score-index-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-score-index-cut-follows-retirement-and-row
  (implies (and (unsigned-byte-p 1 store) (unsigned-byte-p 8 pc)
                (unsigned-byte-p 9 row) (unsigned-byte-p 6 column))
    (equal (svexlist-eval *s03-score-index-expressions*
                         (pairlis$ *s03-score-index-inputs* (list store pc column row)))
           (list (if (and (equal store 1) (equal pc 99) (equal column 63)) 1 0) row)))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-kind svex-quote->val svex-var->name
                            svex-call->fn svex-call->args svex-apply svex-env-lookup
                            4vec-== 4vec-bitand 4vec-concat 4vec-fix 4vec->upper 4vec->lower
                            3vec-bitand 3vec-== 3vec-fix 3vec-p 3vec-reduction-and 3vec-bitnot 3vec-bitxor
                            4vec 2vec 2vec-p 2vec->val bitp)
                           (loghead unsigned-byte-p integer-range-p))))))

(local (defthmd s03-measured-cursor-inputs-give-score-store-and-coordinate
  (implies (and (equal (s03-measured-paths *s03-head-cursor-paths* pre) (list 1 pc age row column 0))
                (equal (s03-measured-paths *s03-head-physical-control-outputs* pre)
                       (list 1 0 retire retire row)))
    (equal (s03-measured-paths *s03-score-index-input-paths* pre) (list retire pc column row)))
  :hints (("Goal" :in-theory (enable s03-measured-paths)))))

(local (defthmd s03-released-head-state-gives-the-retiring-score-index
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-released-head-state-p pre pc age row column)
                  (or (equal pc 98) (equal pc 99))
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (s03-bit-contact-components-fit-p "live" pre)
                  (s03-bit-contact-components-fit-p "slow" pre)
                  (s03-bit-contact-components-fit-p "final_age" pre))
      (equal (s03-measured-paths *s03-observed-score-index-paths* pre)
             (list (if (and (equal pc 99) (equal age 7) (equal column 63)) 1 0) row))))
  :hints (("Goal"
           :use (s03-exact-score-index-cut-checks-the-two-physical-outputs
                 s03-released-head-contacts-fix-the-retirement-clock
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-score-index-inputs*) (inputs *s03-score-index-input-paths*)
                            (outputs *s03-observed-score-index-paths*) (expressions *s03-score-index-expressions*))
                 (:instance s03-score-index-cut-follows-retirement-and-row (store (if (equal age 7) 1 0)))
                 (:instance s03-measured-cursor-inputs-give-score-store-and-coordinate
                            (pre (mv-nth 1 (s03-work-edge env))) (retire (if (equal age 7) 1 0))))
           :in-theory (union-theories '(s03-released-head-state-p cons-equal car-cons cdr-cons
                                       (:e bitp) (:e unsigned-byte-p) (:e equal) (:e not) bitops::unsigned-byte-p-incr)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-score-order-needs-just-the-typed-head-control-rails
  (implies (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
              (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s03-bit-contact-components-fit-p
                                   s03-four-state-words-fit-the-declared-widths-p)))))

(defund s03-measured-head-score-index (pre)
  (let ((ports (s03-measured-paths *s03-observed-score-index-paths* pre)))
    (if (equal (car ports) 1) (list (cadr ports)) nil)))

(defund s03-head-reset-released-and-not-cancelled-p (pre)
  (and (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0)))

(local (defthm s03-valid-head-cursor-is-the-ordered-six-part-record
  (let ((pc (cadr cursor)) (age (nth 2 cursor)) (row (nth 3 cursor)) (column (nth 4 cursor)))
    (implies (s03-head-live-cursor-p cursor)
      (and (equal cursor (list 1 pc age row column 0))
           (or (equal pc 98) (equal pc 99))
           (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
           (or (equal pc 99) (equal column 0)))))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p len true-listp nth)))
  :rule-classes nil))

(local (defthmd s03-valid-cursor-and-quiet-saved-fault-give-the-measured-head-state
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (s03-released-head-state-p pre (cadr cursor) (nth 2 cursor) (nth 3 cursor) (nth 4 cursor))))
  :hints (("Goal"
           :use (stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                 s03-measured-head-fault-is-the-saved-flag-on-the-pre-edge
                 (:instance s03-valid-head-cursor-is-the-ordered-six-part-record (cursor (s03-head-saved-cursor prior))))
           :in-theory (union-theories '(s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-extracted-head-edge-on-the-canonical-cursor
  (implies (and (or (equal pc 98) (equal pc 99)) (unsigned-byte-p 3 age)
                (unsigned-byte-p 9 row) (unsigned-byte-p 6 column) (or (equal pc 99) (equal column 0)))
    (b* (((mv next indices) (s03-head-score-clock (list 1 pc age row column 0))))
      (and (equal next (s03-scheduled-head-clock pc age row column))
           (equal indices (if (and (equal pc 99) (equal age 7) (equal column 63)) (list row) nil)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-extracted-head-clock-advances-the-logit-coordinate-and-score-strobe
                            (ii row) (jj column)))
           :in-theory (union-theories '(s03-head-score-clock s03-head-clock-agrees-p s03-scheduled-head-clock
                                       mv-nth nth car-cons cdr-cons (:e equal) (:e binary-+) (:e zp)
                                       unsigned-byte-p integer-range-p (:e expt))
                                      (theory 'minimal-theory))))))

(defthmd s03-released-source-head-edge-refines-the-extracted-score-order-clock
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (s03-head-saved-cursor prior))
       ((mv expected rows) (s03-head-score-clock cursor)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (and (equal (s03-head-saved-cursor next) expected)
           (equal (s03-measured-head-score-index pre) rows)
           (equal (s03-core-saved-fault next) 0))))
  :hints (("Goal"
           :do-not '(preprocess eliminate-destructors)
           :use ((:instance s03-valid-head-cursor-is-the-ordered-six-part-record (cursor (s03-head-saved-cursor prior)))
                 s03-valid-cursor-and-quiet-saved-fault-give-the-measured-head-state
                 stories260k-fit03-the-saved-core-fault-holds-on-released-edges-with-quiet-fault-checks
                 (:instance s03-released-head-contacts-have-no-bad-instruction-or-result
                            (env (s03-source-edge-environment prior pins common))
                            (pc (cadr (s03-head-saved-cursor prior))) (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior))) (column (nth 4 (s03-head-saved-cursor prior))))
                 (:instance stories260k-fit03-released-nonfaulting-head-clocks-advance-the-saved-cursor
                            (pc (cadr (s03-head-saved-cursor prior))) (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior))) (column (nth 4 (s03-head-saved-cursor prior))))
                 (:instance stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-score-order-needs-just-the-typed-head-control-rails
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-released-head-state-gives-the-retiring-score-index
                            (env (s03-source-edge-environment prior pins common))
                            (pc (cadr (s03-head-saved-cursor prior))) (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior))) (column (nth 4 (s03-head-saved-cursor prior))))
                 (:instance s03-extracted-head-edge-on-the-canonical-cursor
                            (pc (cadr (s03-head-saved-cursor prior))) (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior))) (column (nth 4 (s03-head-saved-cursor prior)))))
           :in-theory (union-theories '(s03-measured-head-score-index s03-head-reset-released-and-not-cancelled-p
                                       (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))


(defthm stories260k-fit03-a-released-live-head-edge-defines-the-physical-score-strobe-and-row
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (s03-head-saved-cursor prior))
       (pc (cadr cursor)) (age (nth 2 cursor)) (row (nth 3 cursor)) (column (nth 4 cursor)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (equal (s03-measured-paths *s03-observed-score-index-paths* pre)
             (list (if (and (equal pc 99) (equal age 7) (equal column 63)) 1 0) row))))
  :hints (("Goal"
           :use ((:instance s03-valid-head-cursor-is-the-ordered-six-part-record (cursor (s03-head-saved-cursor prior)))
                 s03-valid-cursor-and-quiet-saved-fault-give-the-measured-head-state
                 (:instance stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-score-order-needs-just-the-typed-head-control-rails
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-released-head-state-gives-the-retiring-score-index
                            (env (s03-source-edge-environment prior pins common))
                            (pc (cadr (s03-head-saved-cursor prior))) (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior))) (column (nth 4 (s03-head-saved-cursor prior)))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defun s03-run-measured-head-score-clocks (pins prior common)
  (if (or (endp pins) (equal (car (s03-head-saved-cursor prior)) 0)) (mv prior nil t)
    (b* ((env (s03-source-edge-environment prior (car pins) common))
         ((mv next pre &) (s03-work-edge env))
         ((mv last rest released) (s03-run-measured-head-score-clocks (cdr pins) next common)))
      (mv last (append (s03-measured-head-score-index pre) rest)
          (and (s03-head-reset-released-and-not-cancelled-p pre) released)))))

(defthm stories260k-fit03-released-head-prefix-uses-the-extracted-cursor-and-score-indices
  (let ((cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0))
      (b* (((mv last indices released) (s03-run-measured-head-score-clocks pins prior common))
           ((mv scheduled expected-indices) (s03-run-head-score-clocks (len pins) cursor)))
        (implies released
          (and (equal (s03-head-saved-cursor last) scheduled)
               (equal indices expected-indices)
               (equal (s03-core-saved-fault last) 0))))))
  :hints (("Goal" :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (disable s03-head-live-cursor-p s03-head-score-clock s03-head-saved-cursor
                               s03-source-edge-environment s03-work-edge s03-core-saved-fault
                               s03-head-reset-released-and-not-cancelled-p s03-measured-head-score-index))
          ("Subgoal *1/2"
           :use ((:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior))))
           :in-theory (enable s03-head-budget-and-score-count-correct-p))
          ("Subgoal *1/1" :in-theory (enable s03-head-live-cursor-p)))
  :rule-classes nil)

(defthm stories260k-fit03-the-entire-released-logit-head-emits-all-512-score-indices-in-order
  (b* (((mv last indices released) (s03-run-measured-head-score-clocks pins prior common)))
    (implies (and (equal (len pins) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) released)
      (and (equal (s03-head-saved-cursor last) '(0 99 0 0 0 0))
           (equal (s03-core-saved-fault last) 0)
           (equal (len indices) 512) (s03-score-indices-in-order-p indices 0))))
  :hints (("Goal"
           :use (stories260k-fit03-released-head-prefix-uses-the-extracted-cursor-and-score-indices
                 (:instance stories260k-fit03-each-extracted-head-prefix-uses-consecutive-score-indices
                            (clocks (len pins)) (cursor '(1 98 0 0 0 0))))
           :in-theory (union-theories '((:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                       (:e s03-head-scores-already-written) (:e nfix) (:e binary-+)
                                       (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
