(in-package "ACL2")
(include-book "reference-sampled-remaining-prefix-ram"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-working-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-prefix-clock-state-update-keeps-every-unselected-field
  (equal (tp-get field (tp-set key value engine))
         (if (equal field key) value (tp-get field engine)))
  :hints (("Goal" :induct (put-assoc-equal key value engine)
           :in-theory (enable tp-set tp-get put-assoc-equal)))))

(local (defthmd s03-a-prefix-clock-score-update-keeps-the-active-plan-and-operands
  (implies (member-equal field '(:ram :plan :index :tape))
    (equal (tp-get field (ts-score row word engine)) (tp-get field engine)))
  :hints (("Goal"
           :in-theory (union-theories '(ts-score ts-write-row ts-update
                                        s03-a-prefix-clock-state-update-keeps-every-unselected-field
                                        member-equal car-cons cdr-cons endp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defun s03-reference-prefix-after-clock (prefix rom engine)
  (if (and (s03-reference-clock-retires-instruction-p rom engine)
           (equal (1+ (nfix (tp-get :index engine))) (tp-count (car prefix))))
    (cdr prefix)
    prefix))

(local (defthmd s03-a-sampled-core-clock-exposes-the-exact-prefix-tail-and-memory-update
  (b* ((next (mv-nth 0 (ts-core-clock rom engine)))
       (plan (tp-get :plan engine))
       (index (nfix (tp-get :index engine)))
       (tx (s03-sampled-decoded-transaction rom engine))
       (ram (tp-get :ram engine))
       (retire (s03-reference-clock-retires-instruction-p rom engine))
       (end-block (equal (1+ index) (tp-count (car plan)))))
    (implies (s03-sampled-latched-transaction-matches-p rom engine)
      (and (equal (tp-get :plan next) (if (and retire end-block) (cdr plan) plan))
           (equal (nfix (tp-get :index next)) (if retire (if end-block 0 (+ 1 index)) index))
           (equal (tp-get :tape next) (tp-get :tape engine))
           (equal (tp-get :ram next) (if retire (tp-write (nth 2 tx) (nth 3 tx) ram) ram)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-latched-transaction-matches-p
                                        s03-reference-clock-retires-instruction-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        ts-core-clock ts-update
                                        s03-a-prefix-clock-state-update-keeps-every-unselected-field
                                        s03-a-prefix-clock-score-update-keeps-the-active-plan-and-operands
                                        nfix mv-nth endp car-cons cdr-cons
                                        (:e mv-nth) (:e member-equal) (:e equal) (:e zp) (:e nth))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-released-reference-clock-keeps-the-completed-normalization-prefix-ram
  (b* ((next (mv-nth 0 (ts-cycle pin edge rom engine)))
       (after (s03-reference-prefix-after-clock prefix rom engine))
       (tape (tp-get :tape engine)))
    (implies (and (consp prefix)
                  (equal (tp-get :plan engine) (append prefix untouched))
                  (< (nfix (tp-get :index engine)) (tp-count (car prefix)))
                  (s03-sampled-latched-transaction-matches-p rom engine)
                  (equal (car pin) 1) (not (tp-get :tx engine))
                  (not (s03-sampled-reference-receives-clear-p engine)))
      (and (equal (tp-get :plan next) (append after untouched))
           (equal (s03-reference-remaining-prefix-ram after (nfix (tp-get :index next))
                    (tp-get :ram next) rom tape)
                  (s03-reference-remaining-prefix-ram prefix (nfix (tp-get :index engine))
                    (tp-get :ram engine) rom tape)))))
  :hints (("Goal"
           :use (s03-a-sampled-core-clock-exposes-the-exact-prefix-tail-and-memory-update
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                            (pins pin) (s engine) (field :plan))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                            (pins pin) (s engine) (field :index))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                            (pins pin) (s engine) (field :ram))
                 (:instance stories260k-fit03-writing-the-next-reference-instruction-preserves-its-completed-prefix-ram
                            (index (nfix (tp-get :index engine))) (ram (tp-get :ram engine))
                            (tape (tp-get :tape engine))))
           :expand ((append prefix untouched))
           :in-theory (union-theories '(s03-reference-prefix-after-clock s03-sampled-decoded-transaction
                                        s03-sampled-decoded-instruction natp nfix car-cons cdr-cons
                                        (:e nfix) (:e equal) (:e member-equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
