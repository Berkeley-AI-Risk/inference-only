(in-package "SV")
(include-book "source-sampler-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-score-port-expressions*
  (list (svex-call 'bitand
                   (list (svex-call 'bitand (list "store" (svex-call '== (list "pc" 99))))
                         (svex-call '== (list "jj" 63))))
        (svex-call 'concat (list 9 "ii" 0))
        (svex-call 'concat (list 40 "result" 0))))

(defconst *s03-core-score-contacts*
  '(("core" . "store") ("core" . "pc") ("core" . "jj") ("core" . "ii") ("core" . "result")))

(defconst *s03-score-port-cut*
  (pairlis$ '("store" "pc" "jj" "ii" "result") (s03-service-low-equations *s03-core-score-contacts*)))

(defconst *s03-score-ports-composed*
  (with-fast-alist *s03-score-port-cut*
    (svexlist-rewrite-top (svexlist-compose *s03-score-port-expressions* *s03-score-port-cut*))))

(defthm stories260k-fit03-source-score-pins-come-from-the-final-logit-retirement
  (equal (svexlist-eval (s03-service-low-equations '("score_write" "score_index" "score")) env)
         (svexlist-eval *s03-score-ports-composed* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-low-equations '("score_write" "score_index" "score")))
                            (ys *s03-score-ports-composed*)))
           :in-theory (union-theories
                       '((:e s03-service-low-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-core-live-cut*
  (pairlis$ '("rst_n" "busy" "clear" "fault")
            (s03-service-low-equations '("rst_n" "core_busy" "clear" ("core" . "fault")))))

(defconst *s03-core-live-composed*
  (with-fast-alist *s03-core-live-cut*
    (svexlist-rewrite-top
     (svexlist-compose
      (list (svex-call 'bitand
                       (list (svex-call 'bitand
                                       (list (svex-call 'bitand (list "rst_n" "busy"))
                                             (svex-call 'bitnot (list "clear"))))
                             (svex-call 'bitnot (list "fault")))))
      *s03-core-live-cut*))))

(defthm stories260k-fit03-source-core-live-is-qualified-by-reset-clear-and-fault
  (equal (svexlist-eval (s03-service-low-equations '(("core" . "live"))) env)
         (svexlist-eval *s03-core-live-composed* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-low-equations '(("core" . "live"))))
                            (ys *s03-core-live-composed*)))
           :in-theory (union-theories
                       '((:e s03-service-low-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)
