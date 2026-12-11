(in-package "ACL2")
(include-book "reference-sampled-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-the-reference-argument-list-has-one-entry-for-each-template
  (equal (len (tp-args operands indexes ram rom tape)) (len operands))
  :hints (("Goal"
           :induct (tp-args operands indexes ram rom tape)
           :in-theory (e/d (tp-args len) (tp-address tp-index tp-read))))))

(local (defthmd s03-the-reference-argument-list-is-the-numbered-template-evaluation
  (let ((template (nth arg operands)))
    (implies (and (natp arg) (< arg (len operands)))
      (equal (nth arg (tp-args operands indexes ram rom tape))
             (if (consp template)
                 (let ((key (tp-address template indexes)))
                   (list key (tp-read key ram rom tape)))
               (list :immediate (tp-index template indexes))))))
  :hints (("Goal"
           :induct (nth arg operands)
           :in-theory (e/d (nth tp-args len) (tp-address tp-index tp-read))))))

(local (defthm s03-appending-the-indexed-rom-read-preserves-earlier-reference-arguments
  (implies (and (natp arg) (< arg (len args)))
    (equal (nth arg (append args extra)) (nth arg args)))
  :hints (("Goal" :induct (nth arg args)
           :in-theory (enable nth len binary-append)))))

(defthmd s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
  (let* ((decoded (s03-sampled-decoded-instruction sampled))
         (indexes (cadr decoded))
         (operands (cddar decoded))
         (template (nth arg operands))
         (tx (s03-sampled-decoded-transaction rom sampled)))
    (implies (and (natp arg) (< arg (len operands)))
      (equal (nth arg (cadr tx))
             (if (consp template)
                 (let ((key (tp-address template indexes)))
                   (list key (tp-read key (tp-get :ram sampled) rom (tp-get :tape sampled))))
               (list :immediate (tp-index template indexes))))))
  :hints (("Goal"
           :use ((:instance s03-the-reference-argument-list-is-the-numbered-template-evaluation
                            (operands (cddar (s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (s03-sampled-decoded-instruction sampled)))
                            (ram (tp-get :ram sampled)) (tape (tp-get :tape sampled))))
           :in-theory (e/d (s03-sampled-decoded-transaction tp-transaction)
                           (tp-args tp-address tp-index tp-read tp-value tp-get
                            binary-append nth len (tau-system)))
           :do-not-induct t)))
