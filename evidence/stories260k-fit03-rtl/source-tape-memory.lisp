(in-package "SV")
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-storage" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-tape-prior-ports*
  '(("tape_ram" . "CEA") ("tape_ram" . "CEB") "length" ("core" . "tape_addr") "tape_write_data"
    ("tape_ram" . "bp_reg_sync") ("tape_ram" . "ram_MEM")))
(defconst *s03-tape-next-ports* '(("tape_ram" . "ram_MEM") ("core" . "tape_data")))
(defconst *s03-tape-mode-configuration*
  (pairlis$ (s03-output-keys '(("tape_ram" . "bit_width_d0") ("tape_ram" . "bit_width_d1")
                              ("tape_ram" . "bit_width_a0") ("tape_ram" . "bit_width_a1")))
            '(9 9 11 11)))

(defconst *s03-tape-input-equations*
  (with-fast-alist *s03-tape-mode-configuration*
    (svexlist-rewrite-top (svexlist-compose (s03-work-low-equations *s03-tape-prior-ports*)
                                           *s03-tape-mode-configuration*))))

(defconst *s03-tape-actual-equations*
  (with-fast-alist *s03-tape-mode-configuration*
    (svexlist-rewrite-top (svexlist-compose (s03-work-high-equations *s03-tape-next-ports*)
                                           *s03-tape-mode-configuration*))))

(defconst *s03-tape-local-bindings*
  (pairlis$ '("we" "re" "slot" "pos" "d" "old" "ram") *s03-tape-input-equations*))

(defconst *s03-tape-composed-equations*
  (with-fast-alist *s03-tape-local-bindings*
    (svexlist-rewrite-top
     (svexlist-compose (list *s260-tape-next-memory* (svex-call 'partsel (list 0 9 (caddr *s260-tape-next-q*))))
                      *s03-tape-local-bindings*))))

(defthm stories260k-fit03-tape-probes-follow-the-shared-sdpx9b-equations
  (equal (svexlist-eval *s03-tape-actual-equations* env)
         (svexlist-eval *s03-tape-composed-equations* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs *s03-tape-actual-equations*) (ys *s03-tape-composed-equations*)))
           :in-theory (union-theories '((:e s03-four-state-list-equal-p)) (theory 'minimal-theory))))
  :rule-classes nil)
