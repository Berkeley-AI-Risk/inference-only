(in-package "ACL2")
(include-book "reference-sampled-remaining-prefix-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-reference-prefix-history (pins edge rom engine prefix untouched)
  (if (endp pins)
      (and (equal (tp-get :plan engine) (append prefix untouched)) (cons t prefix))
    (b* ((pin (car pins)) ((mv next & &) (ts-cycle pin edge rom engine)))
      (and (consp prefix)
           (equal (tp-get :plan engine) (append prefix untouched))
           (< (nfix (tp-get :index engine)) (tp-count (car prefix)))
           (s03-sampled-latched-transaction-matches-p rom engine)
           (equal (car pin) 1) (not (tp-get :tx engine))
           (not (s03-sampled-reference-receives-clear-p engine))
           (s03-reference-prefix-history
             (cdr pins) (1+ edge) rom next
             (s03-reference-prefix-after-clock prefix rom engine) untouched)))))

(defthmd s03-the-actual-released-prefix-history-keeps-the-completed-prefix-memory
  (b* ((verified (s03-reference-prefix-history pins edge rom engine prefix untouched))
       (final (s03-sampled-reference-after-pins pins edge rom engine))
       (before (s03-reference-remaining-prefix-ram prefix (nfix (tp-get :index engine))
                                                   (tp-get :ram engine) rom (tp-get :tape engine))))
    (implies (car verified)
      (and (equal (tp-get :tape final) (tp-get :tape engine))
           (equal (tp-get :plan final) (append (cdr verified) untouched))
           (equal (s03-reference-remaining-prefix-ram (cdr verified) (nfix (tp-get :index final))
                    (tp-get :ram final) rom (tp-get :tape final))
                  before))))
  :hints (("Goal"
           :induct (s03-reference-prefix-history pins edge rom engine prefix untouched)
           :in-theory (union-theories '(s03-reference-prefix-history s03-sampled-reference-after-pins
                                        car-cons cdr-cons endp binary-append consp-of-append (:e member-equal) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/3"
           :use ((:instance stories260k-fit03-a-released-reference-clock-keeps-the-completed-normalization-prefix-ram
                            (pin (car pins)))
                 (:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (pins (car pins)) (s engine) (field :tape))))))

(local (defthmd s03-appending-a-nonempty-prefix-cannot-leave-the-original-suffix
  (implies (equal (append prefix suffix) suffix) (not (consp prefix)))
  :hints (("Goal" :use ((:instance len-of-append (x prefix) (y suffix)))
           :expand ((len prefix))
           :in-theory (e/d (len) (len-of-append binary-append))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-reference-memory-at-the-completed-normalization-boundary-is-the-actual-entry-ram-run-through-normalization
  (b* ((prefix (tp-rms :final :x 64 0 pos))
       (final (s03-sampled-reference-after-pins pins edge rom engine)))
    (implies (and (car (s03-reference-prefix-history pins edge rom engine prefix untouched))
                  (equal (tp-get :index engine) 0)
                  (equal (tp-get :plan final) untouched))
      (equal (tp-get :ram final)
             (tp-run-plan prefix (tp-get :ram engine) rom (tp-get :tape engine)))))
  :hints (("Goal"
           :use ((:instance s03-the-actual-released-prefix-history-keeps-the-completed-prefix-memory
                            (prefix (tp-rms :final :x 64 0 pos)))
                 (:instance s03-appending-a-nonempty-prefix-cannot-leave-the-original-suffix
                            (prefix (cdr (s03-reference-prefix-history pins edge rom engine
                                           (tp-rms :final :x 64 0 pos) untouched)))
                            (suffix untouched))
                 (:instance s03-a-reference-prefix-computation-starting-at-instruction-zero-is-the-plan-execution
                            (prefix (tp-rms :final :x 64 0 pos))
                            (ram (tp-get :ram engine)) (tape (tp-get :tape engine))))
           :expand ((:free (index ram tape)
                       (s03-reference-remaining-prefix-ram
                         (cdr (s03-reference-prefix-history pins edge rom engine
                                (tp-rms :final :x 64 0 pos) untouched))
                         index ram rom tape)))
           :in-theory (union-theories '((:e equal) (:e nfix)) (theory 'minimal-theory))
           :do-not-induct t)))
