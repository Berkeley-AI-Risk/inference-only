(in-package "SV")
(include-book "sampler-timing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-final-score-entry-fields* (s03-sampler-rising-equations '("phase" "row" "total")))
(defconst *s03-final-score-entry-constant-controls*
  (list (cons "score_write" 1) (cons "score_index" 511) (s14-old-pin "phase" 0)
        (cons "rst_n" 1) (cons "clear" 0)))

(defconst *s03-sampler-final-score-entry-specialized*
  (with-fast-alist *s03-final-score-entry-constant-controls*
    (svexlist-rewrite-top (svexlist-compose *s03-final-score-entry-fields* *s03-final-score-entry-constant-controls*))))

(defthm stories260k-fit03-sampler-entry-phase-row-and-total-are-defined-with-unknown-old-index
  (equal *s03-sampler-final-score-entry-specialized* '(1 0 0))
  :rule-classes nil)

(defund s03-sampler-timing-equations-in-phase (phase)
  (let ((bindings (s03-live-sampler-env phase nil)))
    (with-fast-alist bindings
      (svexlist-rewrite-top (svexlist-compose *s03-sampler-timing-equations* bindings)))))

(defund s03-sampler-timing-equations-before-defined-index (phase)
  (let* ((index (make-svar :name "bit_index" :delay 1))
         (bindings (list (cons index 0)))
         (timing (s03-sampler-timing-equations-in-phase phase)))
    (append (take 2 (with-fast-alist bindings (svexlist-rewrite-top (svexlist-compose timing bindings))))
            (list (if (equal phase 6) 0 (svex-call 'concat (list 6 index 0)))))))

(defthm stories260k-fit03-pre-product-timing-does-not-depend-on-a-defined-bit-index
  (implies (member-equal phase '(1 2 3 4 5 6))
           (equal (svexlist-eval (s03-sampler-timing-equations-in-phase phase) env)
                  (svexlist-eval (s03-sampler-timing-equations-before-defined-index phase) env)))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-sampler-timing-equations-in-phase phase))
                            (ys (s03-sampler-timing-equations-before-defined-index phase))))
           :in-theory (union-theories '((:e s03-sampler-timing-equations-in-phase)
                                       (:e s03-sampler-timing-equations-before-defined-index)
                                       (:e s03-four-state-list-equal-p) member-equal (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
