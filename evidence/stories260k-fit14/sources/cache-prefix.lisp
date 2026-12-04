(in-package "ACL2")
(include-book "program" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (in-theory (disable tp-position tp-head tp-layer tp-run-block tp-transaction
                           tp-decode tp-count tp-value tp-read tp-args tp-write
                           tp-address tp-index tp-loop-env tp-block tp-get
                           tp-attend tp-rope tp-project tp-rms tp-layers
                           (tau-system))))

; A processed prefix ends before the vocabulary head. Each application of
; TP-POSITION is the complete five-layer computation from the executable M1.
(defun m5d-positions (pos count)
  (if (zp count) nil
    (append (tp-position pos) (m5d-positions (1+ pos) (1- count)))))

(defthm m5d-run-plan-append
  (equal (tp-run-plan (append a b) ram rom tape)
         (tp-run-plan b (tp-run-plan a ram rom tape) rom tape))
  :hints (("Goal" :induct (tp-run-plan a ram rom tape))))

(defthm m5d-plan-split
  (implies (and (natp pos) (natp old) (natp more))
           (equal (tp-plan pos (+ old more))
                  (append (m5d-positions pos old) (tp-plan (+ pos old) more))))
  :hints (("Goal" :induct (m5d-positions pos old))))

; Only the first instruction of a position may consult the token tape.
; Indexed embedding and exponentiation use the immutable ROM inside TP-TRANSACTION.
(defun m5d-tape-operands (args)
  (if (atom args) t
    (and (or (not (and (consp (car args)) (eq (caar args) :tape)))
             (equal (car args) '(:tape pos)))
         (m5d-tape-operands (cdr args)))))

(defun m5d-tape-body (body)
  (if (atom body) t
    (and (m5d-tape-operands (cddar body)) (m5d-tape-body (cdr body)))))

(defun m5d-tape-blockp (block n)
  (and (m5d-tape-body (cadr block)) (< (nfix (nth 3 block)) (nfix n))))

(defun m5d-tape-planp (plan n)
  (if (atom plan) t
    (and (m5d-tape-blockp (car plan) n) (m5d-tape-planp (cdr plan) n))))

(defthm m5d-tape-planp-append
  (equal (m5d-tape-planp (append a b) n)
         (and (m5d-tape-planp a n) (m5d-tape-planp b n))))

(local (defthm m5d-tape-body-nth
  (implies (m5d-tape-body body)
           (m5d-tape-operands (cddr (nth idx body))))
  :hints (("Goal" :induct (nth idx body)))))

(local (defthm m5d-same-nontape
  (implies (not (eq (car addr) :tape))
           (equal (tp-read addr ram rom (append tape suffix))
                  (tp-read addr ram rom tape)))
  :hints (("Goal" :in-theory (enable tp-read)))))

(local (defthm m5d-bank-is-template-bank
  (equal (car (tp-address spec env)) (car spec))
  :hints (("Goal" :in-theory (enable tp-address)))))

(local (defthm m5d-tape-source-is-position
  (equal (tp-address '(:tape pos) env) (list :tape (nfix (tp-get 'pos env))))
  :hints (("Goal" :in-theory (enable tp-address tp-indices tp-index)))))

(local (defthm m5d-same-args-on-prefix
 (implies (and (m5d-tape-operands args) (< (nfix (tp-get 'pos env)) (len tape)))
          (equal (tp-args args env ram rom (append tape suffix))
                 (tp-args args env ram rom tape)))
 :hints (("Goal" :induct (m5d-tape-operands args) :in-theory (enable tp-args tp-read)))))

(local (defthm m5d-position-in-loop-env
  (equal (tp-get 'pos (cadr (tp-decode block n))) (nth 3 block))
  :hints (("Goal" :in-theory (enable tp-decode tp-get)))))

(local (defthm m5d-decoded-tape-operands
  (implies (m5d-tape-body (cadr block))
           (m5d-tape-operands (cddar (tp-decode block n))))
  :hints (("Goal" :in-theory (enable tp-decode)))))

(local (defthm m5d-one-transaction-on-prefix
  (implies (m5d-tape-blockp block (len tape))
           (equal (tp-transaction (tp-decode block index) ram rom (append tape suffix))
                  (tp-transaction (tp-decode block index) ram rom tape)))
  :hints (("Goal" :use ((:instance m5d-same-args-on-prefix
                        (args (cddar (tp-decode block index)))
                        (env (cadr (tp-decode block index)))))
                  :in-theory (e/d (tp-transaction)
                            (m5d-same-args-on-prefix))))))

(local (defthm m5d-one-block-on-prefix
  (implies (m5d-tape-blockp block (len tape))
           (equal (tp-run-block remaining block ram rom (append tape suffix))
                  (tp-run-block remaining block ram rom tape)))
  :hints (("Goal" :induct (tp-run-block remaining block ram rom tape)
                  :in-theory (e/d (tp-run-block) (m5d-tape-blockp))))))

(defthm m5d-compute-on-prefix
  (implies (m5d-tape-planp plan (len tape))
           (equal (tp-run-plan plan ram rom (append tape suffix))
                  (tp-run-plan plan ram rom tape)))
  :hints (("Goal" :induct (tp-run-plan plan ram rom tape)
                  :in-theory (disable m5d-tape-blockp))))

(local (defthm m5d-layer-tape-footprint
  (implies (< (nfix pos) (nfix n))
           (m5d-tape-planp (tp-layer ell pos) n))
  :hints (("Goal" :in-theory (enable tp-layer tp-rms tp-project tp-rope tp-attend tp-block)))))

(local (defthm m5d-layers-tape-footprint
  (implies (< (nfix pos) (nfix n))
           (m5d-tape-planp (tp-layers remaining pos) n))
  :hints (("Goal" :induct (tp-layers remaining pos) :in-theory (enable tp-layers)))))

(local (defthm m5d-position-tape-footprint
  (implies (< (nfix pos) (nfix n))
           (m5d-tape-planp (tp-position pos) n))
  :hints (("Goal" :in-theory (enable tp-position tp-block)))))

(defthm m5d-positions-tape-footprint
  (implies (and (natp pos) (natp count) (natp n) (<= (+ pos count) n))
           (m5d-tape-planp (m5d-positions pos count) n))
  :hints (("Goal" :induct (m5d-positions pos count))))

; Evaluation from the RAM after the prefix, before the old head, is exactly
; the entire fresh evaluation, including the suffix's vocabulary head.
(defthm m5d-fresh-greedy-from-positional-prefix
  (equal (tp-greedy rom (append tape suffix))
         (tp-read '(:winner)
           (tp-run-plan (tp-plan (len tape) (len suffix))
             (tp-run-plan (m5d-positions 0 (len tape)) nil rom tape)
             rom (append tape suffix))
           rom (append tape suffix)))
  :hints (("Goal" :use ((:instance m5d-plan-split (pos 0) (old (len tape)) (more (len suffix))))
                  :in-theory (e/d (tp-greedy) (m5d-plan-split tp-run-plan m5d-positions tp-plan))))
  :rule-classes nil)
