(in-package "SV")
(include-book "source-head-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svtv/fsm" :dir :system)

(defconst *s03-head-cursor-paths* (s260-child-paths '("core") (strip-cars *s03-head-cursor-fields*)))
(defconst *s03-head-cursor-fixed-clocks* (list (cons "clk" 1) (s14-old-pin "clk" 0)))
(defconst *s03-head-cursor-dependencies*
  (set-difference-equal (svexlist-vars (cadr *s03-head-schedule-equations*))
                        (strip-cars *s03-head-cursor-fixed-clocks*)))

(defun s03-head-cursor-input-paths (keys)
  (if (endp keys) nil
    (cons (cons "core" (svar->name (car keys))) (s03-head-cursor-input-paths (cdr keys)))))

(defconst *s03-head-cursor-pre-paths* (s03-head-cursor-input-paths *s03-head-cursor-dependencies*))

(defconst *s03-head-cursor-pre-composition*
  (append *s03-head-cursor-fixed-clocks*
          (pairlis$ *s03-head-cursor-dependencies* (s03-work-low-equations *s03-head-cursor-pre-paths*))))

(defconst *s03-head-cursor-derived-next*
  (with-fast-alist *s03-head-cursor-pre-composition*
    (svexlist-rewrite-top (svexlist-subst (cadr *s03-head-schedule-equations*) *s03-head-cursor-pre-composition*))))

(local (defthmd s03-head-source-post-probes-follow-the-compiled-cursor-equations
  (equal (svexlist-eval (s03-work-high-equations *s03-head-cursor-paths*) env)
         (svexlist-eval *s03-head-cursor-derived-next* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-high-equations *s03-head-cursor-paths*))
                            (ys *s03-head-cursor-derived-next*)))
           :in-theory (union-theories '((:e s03-work-high-equations) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-head-cursor-binding-constants-denote-the-two-phases
  (equal (svex-alist-eval *s03-head-cursor-fixed-clocks* env) *s03-head-cursor-fixed-clocks*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-evaluate-head-cursor-substitution
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst expressions bindings)) env)
         (svexlist-eval expressions (svex-alist-eval bindings env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defund s03-clock-the-observed-head-cursor (pre)
  (svexlist-eval (cadr *s03-head-schedule-equations*)
    (append *s03-head-cursor-fixed-clocks*
            (pairlis$ *s03-head-cursor-dependencies* (s03-measured-paths *s03-head-cursor-pre-paths* pre)))))

(defthm stories260k-fit03-physical-core-cursor-clocks-from-the-observed-head-contacts
  (b* (((mv & pre post) (s03-work-edge env)))
    (equal (s03-measured-paths *s03-head-cursor-paths* post) (s03-clock-the-observed-head-cursor pre)))
  :hints (("Goal"
           :use (s03-head-source-post-probes-follow-the-compiled-cursor-equations
                 s03-head-cursor-binding-constants-denote-the-two-phases
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-head-cursor-pre-paths*))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes (paths *s03-head-cursor-paths*))
                 (:instance s03-evaluate-head-cursor-substitution
                            (expressions (cadr *s03-head-schedule-equations*)) (bindings *s03-head-cursor-pre-composition*))
                 (:instance svex-alist-eval-of-append
                            (a *s03-head-cursor-fixed-clocks*)
                            (b (pairlis$ *s03-head-cursor-dependencies* (s03-work-low-equations *s03-head-cursor-pre-paths*))))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-head-cursor-dependencies*) (vals (s03-work-low-equations *s03-head-cursor-pre-paths*))))
           :in-theory (union-theories '(s03-clock-the-observed-head-cursor (:e s03-work-low-equations)
                                       (:e s03-known-measured-paths-p) (:e svexlist-rewrite-top) (:e svexlist-subst)
                                       (:e pairlis$) (:e append) (:e len) (:e svarlist-p) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
