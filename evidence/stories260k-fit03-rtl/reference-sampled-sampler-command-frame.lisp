(in-package "ACL2")
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-preterminal-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-reading-a-reference-frame-field-after-an-update
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-the-reference-local-sampler-does-not-change-the-completed-core-ram-or-request-fields
  (implies (member-equal field '(:ram :owner :plan :seed))
    (equal (tp-get field (mv-nth 0 (ts-sample-clock rom s)))
           (tp-get field s)))
  :hints (("Goal"
           :in-theory (union-theories '(ts-sample-clock ts-update ts-write-row tp-reply
                                        s03-reading-a-reference-frame-field-after-an-update
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e endp) (:e zp) (:e binary-+) (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

; The reference retains the old request number at completion. A fresh
; accepted STEP installs its own edge number. The observer can release its
; physical ownership while the completed reference retains that field.
(defthmd s03-a-released-sampler-pin-retains-the-reference-ram-and-request-fields-through-commit
  (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (not (tp-get :plan s))
                (tp-get :phase s) (not (s03-sampled-reference-receives-clear-p s))
                (member-equal field '(:ram :owner :plan :seed)))
    (equal (tp-get field (mv-nth 0 (ts-cycle pins edge rom s)))
           (tp-get field s)))
  :hints (("Goal"
           :use (s03-the-reference-local-sampler-does-not-change-the-completed-core-ram-or-request-fields
                 s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result)
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-a-ready-reference-sampler-has-a-live-phase
  (implies (s03-reference-sampler-timing-ready-p s)
    (tp-get :phase s))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-sampler-timing-ready-p member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-budget-for-a-nonempty-sampler-prefix-bounds-its-tail
  (implies (and (consp pins) (<= (len pins) budget))
    (and (<= 1 budget)
         (<= (len (cdr pins)) (1- budget))
         (implies (consp (cdr pins)) (< 1 budget))))
  :hints (("Goal" :expand ((len pins) (len (cdr pins))) :in-theory (enable len) :do-not-induct t))))

(defthmd s03-the-released-reference-sampler-preserves-the-computed-ram-and-request-fields-for-its-entire-clock-budget
  (implies (and (s03-reference-sampler-timing-ready-p s)
                (not (tp-get :plan s)) (not (tp-get :tx s))
                (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
                (<= (len pins) (s03-reference-sampler-clocks-left s))
                (member-equal field '(:ram :owner :plan :seed)))
    (equal (tp-get field (s03-sampled-reference-after-pins pins edge rom s))
           (tp-get field s)))
  :hints (("Goal"
           :induct (s03-sampled-reference-after-pins pins edge rom s)
           :in-theory (union-theories '(s03-sampled-reference-after-pins
                                        (:induction s03-sampled-reference-after-pins)
                                        s03-reference-service-prefix-is-released-and-uncancelled-p
                                        len atom endp default-car default-cdr car-cons cdr-cons
                                        (:e endp) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :use (s03-a-ready-reference-sampler-has-a-live-phase
                 (:instance s03-the-budget-for-a-nonempty-sampler-prefix-bounds-its-tail
                            (budget (s03-reference-sampler-clocks-left s)))
                 (:instance s03-a-released-sampler-pin-retains-the-reference-ram-and-request-fields-through-commit
                            (pins (car pins)))
                 (:instance s03-a-released-nonterminal-reference-pin-advances-the-sampler-timing-one-clock
                            (pins (car pins)))
                 (:instance s03-a-released-reference-sampler-pin-before-completion-keeps-the-owner-and-no-core-or-transmit-work
                            (pins (car pins)))
                 (:instance s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
                            (s s)))
           :do-not-induct t)))
