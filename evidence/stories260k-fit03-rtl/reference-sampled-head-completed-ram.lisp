(in-package "ACL2")
(include-book "reference-sampled-head-clock-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-one-released-logit-mac-clock-preserves-the-completed-head-memory
  (let ((next (mv-nth 0 (ts-cycle pin edge rom s))))
    (implies (and (s03-reference-logit-pin-state-p rom pos s)
                  (equal (car pin) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (or (s03-reference-logit-pin-state-p rom pos next) (not (tp-get :plan next)))
           (equal (s03-reference-logit-completed-ram rom pos next)
                  (s03-reference-logit-completed-ram rom pos s)))))
  :hints (("Goal"
           :use ((:instance s03-a-released-reference-logit-pin-preserves-the-completed-arithmetic-before-retirement (pins pin))
                 (:instance s03-a-released-retiring-reference-logit-pin-preserves-the-completed-arithmetic-and-advances (pins pin)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-every-live-released-reference-mac-prefix-preserves-the-completed-head-memory
  (implies (and (or (s03-reference-logit-pin-state-p rom pos s) (not (tp-get :plan s)))
                (s03-reference-live-head-prefix-p pins edge rom s))
    (equal (s03-reference-logit-completed-ram rom pos (s03-sampled-reference-after-pins pins edge rom s))
           (s03-reference-logit-completed-ram rom pos s)))
  :hints (("Goal"
           :induct (s03-reference-live-head-prefix-p pins edge rom s)
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-live-head-prefix-p s03-sampled-reference-after-pins
                                          endp atom (:e consp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :use ((:instance s03-one-released-logit-mac-clock-preserves-the-completed-head-memory
                            (pin (car pins))))))))

(local (defthmd s03-the-completed-reference-mac-memory-is-the-remaining-mac-computation-or-the-final-ram
  (and (implies (s03-reference-head-mac-entry-p rom pos s)
         (and (s03-reference-logit-pin-state-p rom pos s)
              (equal (s03-reference-logit-completed-ram rom pos s)
                     (tp-run-block 32768 (s03-reference-head-logit-block pos)
                                   (tp-get :ram s) rom (tp-get :tape s)))))
       (implies (not (tp-get :plan s))
         (equal (s03-reference-logit-completed-ram rom pos s) (tp-get :ram s))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-head-mac-entry-p s03-reference-logit-pin-state-p
                                        s03-reference-logit-completed-ram (:e consp) (:e nfix)
                                        (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((head '(append clear macs))
         (mac-entry '(s03-sampled-reference-after-pins clear edge rom s))
         (out `(s03-sampled-reference-after-pins ,head edge rom s))
         (cleared '(tp-run-block 512 (s03-reference-head-clear-block pos) (tp-get :ram s) rom (tp-get :tape s)))
         (result `(tp-run-block 32768 (s03-reference-head-logit-block pos) ,cleared rom (tp-get :tape s))))
    `(defthmd s03-the-actual-completed-reference-head-saves-exactly-the-clear-and-tied-mac-result-ram
       (implies (and (natp edge) (equal (len clear) 4096) (equal (len macs) 262144)
                     (s03-reference-logit-clear-pin-state-p rom pos s)
                     (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                     (s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge rom s))
         (equal (tp-get :ram ,out) ,result))
       :hints (("Goal"
                :use ((:instance s03-the-reference-release-condition-splits-at-any-history-boundary
                                 (prefix clear) (suffix macs))
                      (:instance s03-reference-state-after-appended-pins-resumes-the-suffix-at-the-exact-boundary
                                 (prefix clear) (suffix macs))
                      (:instance s03-the-exact-4096-released-clear-pins-run-the-clear-block-before-the-reference-macs
                                 (pins clear))
                      (:instance s03-each-released-reference-mac-prefix-stays-live-through-its-clock-budget
                                 (pins macs) (edge (+ edge 4096)) (s ,mac-entry))
                      (:instance s03-every-live-released-reference-mac-prefix-preserves-the-completed-head-memory
                                 (pins macs) (edge (+ edge 4096)) (s ,mac-entry))
                      (:instance s03-the-completed-reference-mac-memory-is-the-remaining-mac-computation-or-the-final-ram
                                 (s ,mac-entry))
                      (:instance s03-the-completed-reference-mac-memory-is-the-remaining-mac-computation-or-the-final-ram
                                 (s ,out))
                      s03-the-completed-released-reference-head-leaves-no-active-plan-and-no-reply)
                :in-theory (union-theories '(s03-reference-head-mac-entry-p s03-reference-logit-pin-state-p
                                             s03-reference-logit-clocks-left (:e consp) (:e nfix)
                                             (:e binary-+) (:e binary-*) (:e unary--) (:e equal) (:e <))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
