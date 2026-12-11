(in-package "ACL2")
(include-book "reference-sampled-head-live-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-released-history-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-released-live-logit-mac-clock-keeps-the-budget-and-control-relation
  (let ((next (mv-nth 0 (ts-cycle pin edge rom s))))
    (implies (and (s03-reference-logit-pin-state-p rom pos s)
                  (equal (car pin) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (consp (tp-get :plan s)) (not (tp-get :tx s))
           (or (s03-reference-logit-pin-state-p rom pos next) (not (tp-get :plan next)))
           (equal (s03-reference-logit-clocks-left next)
                  (1- (s03-reference-logit-clocks-left s))))))
  :hints (("Goal"
           :use ((:instance s03-a-released-reference-logit-pin-preserves-the-completed-arithmetic-before-retirement
                            (pins pin))
                 (:instance s03-a-released-retiring-reference-logit-pin-preserves-the-completed-arithmetic-and-advances
                            (pins pin)))
           :in-theory (union-theories '(s03-reference-logit-pin-state-p (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-inactive-reference-mac-plan-has-no-clock-budget
  (implies (not (tp-get :plan s)) (equal (s03-reference-logit-clocks-left s) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-logit-clocks-left (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-each-released-reference-mac-prefix-stays-live-through-its-clock-budget
  (implies (and (or (s03-reference-logit-pin-state-p rom pos s) (not (tp-get :plan s)))
                (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
                (<= (len pins) (s03-reference-logit-clocks-left s)))
    (s03-reference-live-head-prefix-p pins edge rom s))
  :hints (("Goal"
           :induct (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
           :in-theory (union-theories '(s03-reference-service-prefix-is-released-and-uncancelled-p
                                        s03-reference-live-head-prefix-p len endp
                                        (:type-prescription len) (:e consp) (:e equal)
                                        (:e binary-+) (:e <) fold-consts-in-+)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-an-inactive-reference-mac-plan-has-no-clock-budget
                 (:instance s03-a-released-live-logit-mac-clock-keeps-the-budget-and-control-relation
                            (pin (car pins)))))))

(local (defthmd s03-a-reference-head-prefix-can-be-joined-at-the-exact-pin-boundary
  (implies (natp edge)
    (equal (s03-reference-live-head-prefix-p (append prefix suffix) edge rom s)
           (and (s03-reference-live-head-prefix-p prefix edge rom s)
                (s03-reference-live-head-prefix-p
                  suffix (+ edge (len prefix)) rom (s03-sampled-reference-after-pins prefix edge rom s)))))
  :hints (("Goal"
           :induct (s03-sampled-reference-after-pins prefix edge rom s)
           :in-theory (e/d (s03-sampled-reference-after-pins s03-reference-live-head-prefix-p append len natp)
                           (ts-cycle mv-nth))))))

(local (defthmd s03-the-reference-clear-and-mac-entry-counts-are-exact
  (and (implies (and (s03-reference-logit-clear-pin-state-p rom pos s)
                     (equal (tp-get :index s) 0) (equal (tp-get :age s) 0))
         (equal (s03-reference-logit-clear-clocks-left pos s) 4096))
       (implies (s03-reference-head-mac-entry-p rom pos s)
         (and (s03-reference-logit-pin-state-p rom pos s)
              (equal (s03-reference-logit-clocks-left s) 262144))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-head-mac-entry-p s03-reference-logit-clear-pin-state-p
                                        s03-reference-logit-pin-state-p s03-reference-logit-clear-clocks-left
                                        s03-reference-logit-clocks-left car-cons (:e consp) (:e nfix)
                                        (:e binary-+) (:e binary-*) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-complete-released-reference-head-is-live-from-clear-entry-through-the-last-mac-clock
  (implies (and (natp edge) (equal (len clear) 4096) (equal (len macs) 262144)
                (s03-reference-logit-clear-pin-state-p rom pos s)
                (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                (s03-reference-service-prefix-is-released-and-uncancelled-p (append clear macs) edge rom s))
    (s03-reference-live-head-prefix-p (append clear macs) edge rom s))
  :hints (("Goal"
           :use ((:instance s03-the-reference-release-condition-splits-at-any-history-boundary
                            (prefix clear) (suffix macs))
                 (:instance s03-the-exact-4096-released-clear-pins-run-the-clear-block-before-the-reference-macs
                            (pins clear))
                 (:instance s03-each-released-reference-pin-of-the-clear-prefix-has-an-active-head-plan-and-no-reply
                            (pins clear))
                 (:instance s03-each-released-reference-mac-prefix-stays-live-through-its-clock-budget
                            (pins macs) (edge (+ edge 4096))
                            (s (s03-sampled-reference-after-pins clear edge rom s)))
                 (:instance s03-the-reference-clear-and-mac-entry-counts-are-exact
                            (s (s03-sampled-reference-after-pins clear edge rom s)))
                 s03-the-reference-clear-and-mac-entry-counts-are-exact
                 (:instance s03-a-reference-head-prefix-can-be-joined-at-the-exact-pin-boundary
                            (prefix clear) (suffix macs)))
           :in-theory (union-theories '((:e <) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-every-live-reference-head-prefix-keeps-the-request-tape-and-generator-fields
  (implies (and (s03-reference-live-head-prefix-p pins edge rom s)
                (member-equal field '(:rng :seed :tape :owner)))
    (equal (tp-get field (s03-sampled-reference-after-pins pins edge rom s))
           (tp-get field s)))
  :hints (("Goal"
           :induct (s03-reference-live-head-prefix-p pins edge rom s)
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-live-head-prefix-p s03-sampled-reference-after-pins
                                          endp member-equal (:e consp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :use ((:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (pins (car pins)))))))
