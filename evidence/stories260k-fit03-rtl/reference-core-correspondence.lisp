(in-package "ACL2")
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defun s03-reference-core-data (model)
  (list (tp-get :age model) (tp-get :index model) (tp-get :owner model)
        (tp-get :ram model) (tp-get :tape model) (tp-get :txn model)))

(defund s03-reference-core-matches-p (sampled greedy greedy-tail)
  (and (equal (s03-reference-core-data sampled) (s03-reference-core-data greedy))
       (equal (tp-get :plan greedy) (append (tp-get :plan sampled) greedy-tail))))

(defun s03-reference-core-events (events)
  (if (endp events) nil
    (if (member-eq (caar events) '(:score-store :score-maximum))
        (s03-reference-core-events (cdr events))
      (cons (car events) (s03-reference-core-events (cdr events))))))

(defun s03-reference-greedy-tail (start tape)
  (let ((plan (tp-plan (nfix start) (- (len tape) (nfix start)))))
    (nthcdr (- (len plan) 2) plan)))

(local (defthm s03-reference-greedy-plan-has-the-two-selection-blocks
  (<= 2 (len (tp-plan start count)))
  :hints (("Goal" :induct (tp-plan start count)
           :in-theory (e/d (tp-plan tp-head) (tp-position tp-rms))))
  :rule-classes :linear))

(defthm stories260k-fit03-reference-step-uses-the-greedy-plan-up-to-its-selection-blocks
  (let ((tail (s03-reference-greedy-tail start tape)))
    (and (equal (len tail) 2)
         (equal (append (ts-core-plan start tape) tail)
                (tp-plan (nfix start) (- (len tape) (nfix start))))))
  :hints (("Goal"
           :use ((:instance s03-reference-greedy-plan-has-the-two-selection-blocks
                            (start (nfix start)) (count (- (len tape) (nfix start))))
                 (:instance append-of-take-and-nthcdr
                            (x (tp-plan (nfix start) (- (len tape) (nfix start))))
                            (n (- (len (tp-plan (nfix start) (- (len tape) (nfix start)))) 2))))
           :in-theory (e/d (s03-reference-greedy-tail ts-core-plan butlast)
                           (append-of-take-and-nthcdr tp-plan))))
  :rule-classes nil)

(local (defthm s03-core-events-of-append
  (equal (s03-reference-core-events (append a b))
         (append (s03-reference-core-events a) (s03-reference-core-events b)))
  :hints (("Goal" :induct (s03-reference-core-events a)))))

(local (defthm s03-core-reads-have-no-sampler-events
  (equal (s03-reference-core-events (tp-reads args owner)) (tp-reads args owner))
  :hints (("Goal" :induct (tp-reads args owner)))))

(local (defthm s03-core-get-after-update
  (equal (tp-get key (tp-set field value model))
         (if (equal key field) value (tp-get key model)))
  :hints (("Goal" :induct (put-assoc-equal field value model)
           :in-theory (enable tp-get tp-set put-assoc-equal assoc-equal)))))

(local (defthm s03-greedy-plan-retains-the-active-block-and-the-tail
  (implies (and (consp sampled-plan) (equal greedy-plan (append sampled-plan greedy-tail)))
    (and (equal (car greedy-plan) (car sampled-plan))
         (equal (cdr greedy-plan) (append (cdr sampled-plan) greedy-tail))))
  :hints (("Goal" :expand ((append sampled-plan greedy-tail))))
  :rule-classes nil))

(local (defthm s03-a-nonempty-greedy-tail-keeps-the-plan-active
  (implies (consp greedy-tail)
           (consp (append sampled-plan greedy-tail)))))

(defthm stories260k-fit03-reference-sampled-core-follows-the-greedy-core-until-the-sampler
  (implies (and (s03-reference-core-matches-p sampled greedy greedy-tail)
                (consp (tp-get :plan sampled)) (consp greedy-tail))
    (mv-let (next-sampled sampled-events sampled-commit) (ts-core-clock rom sampled)
      (mv-let (next-greedy greedy-events greedy-commit) (tp-engine rom greedy)
        (and (s03-reference-core-matches-p next-sampled next-greedy greedy-tail)
             (equal (s03-reference-core-events sampled-events) greedy-events)
             (not sampled-commit) (not greedy-commit)))))
  :hints (("Goal"
           :use ((:instance s03-greedy-plan-retains-the-active-block-and-the-tail
                            (sampled-plan (tp-get :plan sampled)) (greedy-plan (tp-get :plan greedy))))
           :in-theory (e/d (s03-reference-core-matches-p s03-reference-core-data ts-core-clock tp-engine
                            ts-update ts-score ts-write-row s03-reference-core-events)
                           (tp-get tp-set tp-decode tp-transaction tp-reads tp-count tp-write tp-slot))))
  :rule-classes nil)
