(in-package "SV")
(include-book "source-sampler-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-tape-write-pins* '(("tape_ram" . "CEA") ("tape_ram" . "ADA") ("tape_ram" . "DI")))
(defconst *s03-tape-write-inputs* '("append_ok" "done" "length" "winner" "argument"))

(defconst *s03-tape-write-spec*
  (list
   (svex-call 'bitor (list "append_ok" "done"))
   (svex-call 'concat (list 3 0 (svex-call 'concat (list 8 "length" 0))))
   (svex-call '? (list "done" "winner" (svex-call 'concat (list 9 "argument" 0))))))

(defconst *s03-tape-write-substitution*
  (pairlis$ *s03-tape-write-inputs* (s03-service-low-equations *s03-tape-write-inputs*)))

(defconst *s03-tape-write-composed*
  (with-fast-alist *s03-tape-write-substitution*
    (svexlist-rewrite-top (svexlist-compose *s03-tape-write-spec* *s03-tape-write-substitution*))))

(defthm stories260k-fit03-source-tape-pins-are-driven-by-append-or-sampler-completion
  (equal (svexlist-eval (s03-service-low-equations *s03-tape-write-pins*) env)
         (svexlist-eval *s03-tape-write-composed* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-low-equations *s03-tape-write-pins*))
                            (ys *s03-tape-write-composed*)))
           :in-theory (union-theories
                       '((:e s03-service-low-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)
