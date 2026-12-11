(in-package "SV")
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-live-timing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-live-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-clock-timing-field-names* '("phase" "row" "bit_index"))
(defconst *s03-source-local-timing-equations*
  (s03-select-sampler-field-expressions *s03-clock-timing-field-names*
                                       *s03-sampler-storage-names* *s03-sampler-source-local-next*))

(defund s03-local-timing-state (saved)
  (list (car saved) (cadr saved) (nth 17 saved)))

(local (defthmd s03-selecting-only-the-live-timing-fields-commutes-with-eval
  (implies (equal (len names) (len equations))
    (equal (s03-select-sampler-field-expressions keep names (svexlist-eval equations env))
           (svexlist-eval (s03-select-sampler-field-expressions keep names equations) env)))
  :hints (("Goal" :induct (s03-select-sampler-field-expressions keep names equations)
           :in-theory (enable s03-select-sampler-field-expressions svexlist-eval)))))

(local (defthmd s03-sampler-timing-bit-index-is-the-last-register
  (equal (nth 17 words) (cadr (cddddr (cddddr (cddddr (cddddr words))))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-selecting-the-timing-fields-from-the-eighteen-registers-gives-the-timing-view
  (equal (s03-select-sampler-field-expressions *s03-clock-timing-field-names* *s03-sampler-storage-names* words)
         (s03-local-timing-state words))
  :hints (("Goal"
           :in-theory (union-theories '(s03-select-sampler-field-expressions s03-local-timing-state
                                       s03-sampler-timing-bit-index-is-the-last-register
                                       (:e zp) (:e binary-+) (:e member-equal) cdr-cons car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-specializing-the-live-phase-commutes-with-selecting-the-timing-words
  (implies (member-equal phase '(1 2 3 4 5 6 7 8 9))
    (and (equal (s03-select-sampler-field-expressions *s03-clock-timing-field-names* *s03-sampler-storage-names*
                   (s03-specialize-live-row-equations *s03-sampler-source-local-next* phase))
                (s03-specialize-live-row-equations *s03-source-local-timing-equations* phase))
         (equal (len (s03-specialize-live-row-equations *s03-sampler-source-local-next* phase)) 18)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-select-sampler-field-expressions) (:e s03-specialize-live-row-equations)
                                       (:e len) (:e equal) member-equal)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-active-local-clock-projects-the-three-timing-equations
  (implies (and (equal (len saved) 18) (s03-live-sampler-phase-p saved))
    (equal (s03-local-timing-state (s03-live-sampler-edge saved))
           (svexlist-eval (s03-specialize-live-row-equations *s03-source-local-timing-equations* (car saved))
                          (s03-live-local-clock-environment saved 0 0 0 acl2::*s03-packed-sampling-image*))))
  :hints (("Goal"
           :use ((:instance s03-live-local-sampler-clock-evaluates-all-specialized-fields
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-specializing-the-live-phase-commutes-with-selecting-the-timing-words (phase (car saved)))
                 (:instance s03-selecting-only-the-live-timing-fields-commutes-with-eval
                            (keep *s03-clock-timing-field-names*) (names *s03-sampler-storage-names*)
                            (equations (s03-specialize-live-row-equations *s03-sampler-source-local-next* (car saved)))
                            (env (s03-live-local-clock-environment saved 0 0 0 acl2::*s03-packed-sampling-image*))))
           :in-theory (union-theories '(s03-live-sampler-edge s03-live-sampler-phase-p
                                       s03-selecting-the-timing-fields-from-the-eighteen-registers-gives-the-timing-view
                                       (:e len) member-equal (:e integerp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-specialized-timing-cut-only-reads-row-and-index
  (implies (member-equal phase '(1 2 3 4 5 6 7 8 9))
    (let ((normalized (s03-specialize-live-row-equations *s03-source-local-timing-equations* phase)))
      (and (equal normalized (s03-specialize-live-row-equations *s03-sampler-timing-equations* phase))
           (subsetp-equal (svexlist-vars normalized) (s03-delay-keys '("row" "bit_index"))))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-specialize-live-row-equations) (:e svexlist-vars) (:e s03-delay-keys)
                                       (:e subsetp-equal) member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(defund s03-sampled-numeric-timing-cut-ready-p (saved)
  (and (s03-typed-sampler-registers-p saved) (s03-live-sampler-phase-p saved)
       (unsigned-byte-p 9 (cadr saved))
       (or (not (equal (car saved) 7)) (unsigned-byte-p 6 (nth 17 saved)))))

(defund s03-saved-local-sampler-clock-budget (saved)
  (s03-sampler-clocks-left (car saved) (cadr saved) (nth 17 saved)))

(defund s03-evaluate-the-local-numeric-timing-cut (phase row bit-index)
  (svexlist-eval (s03-specialize-live-row-equations *s03-source-local-timing-equations* phase)
                 (list (s14-old-pin "row" row) (s14-old-pin "bit_index" bit-index))))

(local (defthmd s03-the-complete-saver-and-the-numeric-timing-cut-use-the-same-input-words
  (implies (and (equal (len saved) 18) (s03-live-sampler-phase-p saved))
    (let ((timing (s03-specialize-live-row-equations *s03-source-local-timing-equations* (car saved))))
      (svex-envs-agree (svexlist-vars timing)
        (s03-live-local-clock-environment saved 0 0 0 acl2::*s03-packed-sampling-image*)
        (list (s14-old-pin "row" (cadr saved)) (s14-old-pin "bit_index" (nth 17 saved))))))
  :hints (("Goal"
           :in-theory (enable s03-live-sampler-phase-p s03-specialize-live-row-equations
                              s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin)))))

(local (defmacro s03-check-numeric-timing-phase (name phase)
  (let ((index (if (equal phase 7) 'upper '(4vec upper lower))))
    `(fgl::def-fgl-thm ,name
       (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 upper) (unsigned-byte-p 6 lower)
                     ,@(if (equal phase 7) '((equal upper lower)) nil))
         (equal (s03-evaluate-the-local-numeric-timing-cut ,phase row ,index)
                (s03-sampler-timing-next ,phase row ,index)))
       :rule-classes nil))))

(local (s03-check-numeric-timing-phase s03-check-read-score-clock 1))
(local (s03-check-numeric-timing-phase s03-check-gap-clock 2))
(local (s03-check-numeric-timing-phase s03-check-lookup-clock 3))
(local (s03-check-numeric-timing-phase s03-check-sum-clock 4))
(local (s03-check-numeric-timing-phase s03-check-draw-sum-clock 5))
(local (s03-check-numeric-timing-phase s03-check-draw-rotate-clock 6))
(local (s03-check-numeric-timing-phase s03-check-product-clock 7))
(local (s03-check-numeric-timing-phase s03-check-read-mass-clock 8))
(local (s03-check-numeric-timing-phase s03-check-cross-clock 9))

(local (defthmd s03-identical-defined-rails-are-the-binary-index
  (implies (unsigned-byte-p 6 index)
    (equal (4vec index index) index))
  :hints (("Goal" :in-theory (enable 4vec)))))

(local (defthm s03-one-typed-numeric-timing-cut-clock
  (implies (and (member-equal phase '(1 2 3 4 5 6 7 8 9))
                (unsigned-byte-p 9 row) (unsigned-byte-p 6 upper) (unsigned-byte-p 6 lower)
                (or (not (equal phase 7)) (equal upper lower)))
    (let ((idx (4vec upper lower)))
      (equal (s03-evaluate-the-local-numeric-timing-cut phase row idx)
             (s03-sampler-timing-next phase row idx))))
  :hints (("Goal"
           :use (s03-check-read-score-clock s03-check-gap-clock s03-check-lookup-clock
                 s03-check-sum-clock s03-check-draw-sum-clock s03-check-draw-rotate-clock
                 s03-check-product-clock s03-check-read-mass-clock s03-check-cross-clock)
           :in-theory (union-theories '(member-equal (:e equal) s03-identical-defined-rails-are-the-binary-index)
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defun s03-width-field-induction (index fields words)
  (declare (xargs :measure (nfix index)))
  (if (zp index) (list fields words)
    (s03-width-field-induction (1- index) (cdr fields) (cdr words)))))

(local (defthmd s03-a-declared-field-has-two-width-correct-rails
  (let ((word (nth index words)) (width (cadr (nth index fields))))
    (implies (and (natp index) (< index (len fields))
                  (s03-four-state-words-fit-the-declared-widths-p fields words))
      (and (4vec-p word) (unsigned-byte-p width (4vec->upper word))
           (unsigned-byte-p width (4vec->lower word)))))
  :hints (("Goal" :induct (s03-width-field-induction index fields words)
           :in-theory (e/d (s03-four-state-words-fit-the-declared-widths-p len nth)
                           (unsigned-byte-p 4vec-p 4vec->upper 4vec->lower))))))

(local (defthmd s03-the-timing-view-can-use-both-rails-of-an-unknown-old-index
  (let ((word (nth 17 saved)))
    (implies (s03-typed-sampler-registers-p saved)
      (and (unsigned-byte-p 6 (4vec->upper word)) (unsigned-byte-p 6 (4vec->lower word))
           (equal (4vec (4vec->upper word) (4vec->lower word)) word))))
  :hints (("Goal"
           :use ((:instance 4vec-elim (x (nth 17 saved)))
                 (:instance s03-a-declared-field-has-two-width-correct-rails
                            (index 17) (fields *s03-sampler-storage*) (words saved)))
           :in-theory (union-theories '(s03-typed-sampler-registers-p (:e nth) (:e len) (:e <) (:e natp)
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-defined-product-index-has-identical-rails
  (implies (unsigned-byte-p 6 index)
    (equal (4vec->upper index) (4vec->lower index)))
  :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower 4vec-fix 4vec-p)))))

(defthm stories260k-fit03-actual-local-sampler-phase-row-and-product-index-follow-the-clock-budget
  (implies (s03-sampled-numeric-timing-cut-ready-p saved)
    (equal (s03-local-timing-state (s03-live-sampler-edge saved))
           (s03-sampler-timing-next (car saved) (cadr saved) (nth 17 saved))))
  :hints (("Goal"
           :use (s03-the-compiled-active-local-clock-projects-the-three-timing-equations
                 s03-the-timing-view-can-use-both-rails-of-an-unknown-old-index
                 s03-the-complete-saver-and-the-numeric-timing-cut-use-the-same-input-words
                 (:instance s03-one-typed-numeric-timing-cut-clock
                            (phase (car saved)) (row (cadr saved))
                            (upper (4vec->upper (nth 17 saved))) (lower (4vec->lower (nth 17 saved))))
                 (:instance svexlist-eval-when-envs-agree
                            (x (s03-specialize-live-row-equations *s03-source-local-timing-equations* (car saved)))
                            (env1 (s03-live-local-clock-environment saved 0 0 0 acl2::*s03-packed-sampling-image*))
                            (env2 (list (s14-old-pin "row" (cadr saved)) (s14-old-pin "bit_index" (nth 17 saved))))))
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-evaluate-the-local-numeric-timing-cut
                                        s03-live-sampler-phase-p s03-typed-sampler-registers-p
                                        member-equal (:e <) (:e unsigned-byte-p) (:e not) (:e equal) (:e integerp)
                                        s03-the-defined-product-index-has-identical-rails)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
