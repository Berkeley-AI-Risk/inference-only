(in-package "SV")
(include-book "source-sampler-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-sampler-phase-writes*
  '((0)
    (1 "phase" "row_data")
    (2 "phase" "difference")
    (3 "phase" "mass")
    (4 "phase" "row" "rows" "total")
    (5 "phase" "sum_words")
    (6 "phase" "draw_bits" "bit_index" "target_work")
    (7 "phase" "draw_bits" "target_work" "bit_index" "prefix" "row" "selected")
    (8 "phase" "row_data")
    (9 "phase" "row" "prefix" "selected" "state_lo" "state_hi")))

(defund s03-sampler-phase-retained-fields (phase)
  (set-difference-equal *s03-sampler-storage-names* (cdr (assoc-equal phase *s03-sampler-phase-writes*))))

(defun s03-select-sampler-field-expressions (keep names expressions)
  (if (endp names) nil
    (let ((rest (s03-select-sampler-field-expressions keep (cdr names) (cdr expressions))))
      (if (member-equal (car names) keep) (cons (car expressions) rest) rest))))

(defund s03-sampler-phase-before-fields (phase)
  (let ((keep (s03-sampler-phase-retained-fields phase))
        (known-phase (list (s14-old-pin "phase" phase))))
    (svexlist-rewrite-top
     (svexlist-compose
      (s03-select-sampler-field-expressions
       keep *s03-sampler-storage-names*
       (s03-sampler-storage-expressions *s03-sampler-storage* (s03-delay-keys *s03-sampler-storage-names*)))
      known-phase))))

(defund s03-sampler-phase-next-fields (phase)
  (let* ((keep (s03-sampler-phase-retained-fields phase))
         (controls (list (cons "rst_n" 1) (cons "clear" 0) (cons "seed_write" 0) (cons "score_write" 0)
                         (s14-old-pin "phase" phase))))
    (with-fast-alist controls
      (svexlist-rewrite-top
       (svexlist-compose (s03-select-sampler-field-expressions
                          keep *s03-sampler-storage-names* *s03-sampler-source-local-next*)
                         controls)))))

(defthm stories260k-fit03-sampler-live-phases-preserve-unwritten-fields
  (implies (member-equal phase '(0 1 2 3 4 5 6 7 8 9))
    (equal (svexlist-eval (s03-sampler-phase-next-fields phase) env)
           (svexlist-eval (s03-sampler-phase-before-fields phase) env)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-sampler-phase-next-fields) (:e s03-sampler-phase-before-fields)
                                       member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)
