(in-package "SV")
(include-book "source-sampler-register-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-sampler-apply-field-updates (names written values saved)
  (if (endp names) nil
    (if (member-equal (car names) written)
        (cons (car values) (s03-sampler-apply-field-updates (cdr names) written (cdr values) (cdr saved)))
      (cons (car saved) (s03-sampler-apply-field-updates (cdr names) written values (cdr saved))))))

(local (defun s03-sampler-frame-project-induct (names saved next)
  (if (endp names) (list saved next)
    (s03-sampler-frame-project-induct (cdr names) (cdr saved) (cdr next)))))

(local (defthmd s03-retained-values-and-written-values-determine-the-next-state
  (implies (and (true-listp next) (equal (len names) (len next)) (equal (len names) (len saved))
                (equal (s03-select-sampler-field-expressions (set-difference-equal names written) names next)
                       (s03-select-sampler-field-expressions (set-difference-equal names written) names saved)))
    (equal (s03-sampler-apply-field-updates names written (s03-select-sampler-field-expressions written names next) saved)
           next))
  :hints (("Goal" :induct (s03-sampler-frame-project-induct names saved next)
           :in-theory (enable s03-select-sampler-field-expressions s03-sampler-apply-field-updates
                              set-difference-equal len true-listp)))))

(defthmd s03-local-sampler-clock-returns-the-complete-register-list
  (let ((next (s03-sampler-local-clock saved inputs rom)))
    (and (true-listp next) (equal (len next) 18)))
  :hints (("Goal"
           :in-theory (e/d (s03-sampler-local-clock) (svexlist-eval)))))

(defthmd s03-saved-sampler-state-is-a-complete-register-list
  (let ((saved (s03-service-sampler-state env)))
    (and (true-listp saved) (equal (len saved) 18)))
  :hints (("Goal"
           :in-theory (e/d (s03-service-sampler-state) (svexlist-eval)))))

(defthmd s03-reconstruct-live-sampler-clock-from-its-written-fields
  (implies (and (true-listp saved) (equal (len saved) 18)
                (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved)
                (member-equal (car saved) '(1 2 3 4 5 6 7 8 9)))
    (let* ((written (s03-live-sampler-written-fields (car saved)))
           (next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)))
      (equal next
             (s03-sampler-apply-field-updates *s03-sampler-storage-names* written
               (s03-select-sampler-field-expressions written *s03-sampler-storage-names* next)
               saved))))
  :hints (("Goal"
           :use (stories260k-fit03-live-sampler-clock-keeps-the-saved-values-of-unwritten-registers
                 (:instance s03-local-sampler-clock-returns-the-complete-register-list
                            (inputs (list 1 0 0 seed 0 index score)))
                 (:instance s03-retained-values-and-written-values-determine-the-next-state
                            (names *s03-sampler-storage-names*) (written (s03-live-sampler-written-fields (car saved)))
                            (next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))))
           :in-theory (union-theories '(s03-sampler-phase-retained-fields s03-live-sampler-written-fields
                                       (:e len) member-equal (:e equal))
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-live-sampler-clock-is-the-saved-state-with-the-phase-writes
  (implies (and (true-listp saved) (equal (len saved) 18)
                (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved)
                (member-equal (car saved) '(1 2 3 4 5 6 7 8 9)))
    (let* ((phase (car saved))
           (values (svexlist-eval (s03-direct-sampler-phase-written-equations phase)
                                  (s03-live-local-clock-environment saved seed index score rom))))
      (equal (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)
             (s03-sampler-apply-field-updates *s03-sampler-storage-names*
                                              (s03-live-sampler-written-fields phase) values saved))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates
                 stories260k-fit03-live-sampler-clock-keeps-the-saved-values-of-unwritten-registers
                 (:instance s03-local-sampler-clock-returns-the-complete-register-list (inputs (list 1 0 0 seed 0 index score)))
                 (:instance s03-retained-values-and-written-values-determine-the-next-state
                            (names *s03-sampler-storage-names*) (written (s03-live-sampler-written-fields (car saved)))
                            (next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))))
           :in-theory (union-theories '(s03-sampler-phase-retained-fields s03-live-sampler-written-fields
                                       (:e len) member-equal (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
