(in-package "SV")
(include-book "source-sampled-pre-head-marked-cache-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-transaction-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-nonempty-within-slot-prefix-has-time-for-its-first-clock-before-retirement
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) last-age))
    (and (< age last-age)
         (natp (1+ age))
         (<= (+ (+ 1 age) (len (cdr pins))) last-age)))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-a-latched-reference-slot-does-not-retire-before-its-last-age
  (implies (and (natp (acl2::tp-get :age reference))
                (acl2::s03-sampled-latched-transaction-matches-p rom reference)
                (< (acl2::tp-get :age reference)
                   (1- (acl2::tp-slot (car (acl2::s03-sampled-decoded-transaction rom reference))))))
    (not (acl2::s03-reference-clock-retires-instruction-p rom reference)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-clock-retires-instruction-p
                                        acl2::s03-sampled-latched-transaction-matches-p
                                        acl2::s03-sampled-decoded-transaction
                                        acl2::s03-sampled-decoded-instruction nfix zp natp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-released-binary-slot-step-preserves-the-plan-tape-and-marks-before-retirement
  (b* (((list & edge & reference) frame)
       (rom (acl2::stories260k-fixed-rom))
       (after (cadddr (s03-sampled-hold-frame-step pin frame)))
       (tx (acl2::s03-sampled-decoded-transaction rom reference))
       (age (acl2::tp-get :age reference)))
    (implies (and (natp age) (natp edge) (consp (acl2::tp-get :plan reference))
                  (not (acl2::tp-get :tx reference))
                  (acl2::s03-sampled-latched-transaction-matches-p rom reference)
                  (equal (car pin) 1) (not (acl2::s03-sampled-reference-receives-clear-p reference))
                  (< age (1- (acl2::tp-slot (car tx)))))
      (and (equal (acl2::tp-get :age after) (1+ age))
           (equal (acl2::tp-get :plan after) (acl2::tp-get :plan reference))
           (equal (acl2::tp-get :tape after) (acl2::tp-get :tape reference))
           (equal (acl2::s03-sampled-decoded-transaction rom after) tx)
           (equal (acl2::s03-reference-clock-scratch-marks rom reference marks) marks)
           (acl2::s03-sampled-latched-transaction-matches-p rom after)
           (not (acl2::tp-get :tx after)))))
  :hints (("Goal"
           :use ((:instance s03-a-latched-reference-slot-does-not-retire-before-its-last-age
                            (rom (acl2::stories260k-fixed-rom)) (reference (cadddr frame)))
                 (:instance acl2::s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
                            (acl2::pins pin) (acl2::edge (cadr frame)) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::s (cadddr frame)) (acl2::marks marks))
                 (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                            (acl2::pins pin) (acl2::edge (cadr frame)) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::s (cadddr frame)))
                 s03-the-first-four-hold-frame-fields-are-the-paired-observer-step)
           :in-theory (union-theories '(acl2::s03-sampled-latched-transaction-matches-p
                                        nfix natp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defun s03-induct-on-slot-frames-and-marks (pins frame marks)
  (if (endp pins) (cons frame marks)
    (s03-induct-on-slot-frames-and-marks
      (cdr pins) (s03-sampled-hold-frame-step (car pins) frame)
      (acl2::s03-reference-clock-scratch-marks
        (acl2::stories260k-fixed-rom) (cadddr frame) marks)))))

(defthmd stories260k-fit03-a-released-slot-prefix-before-retirement-keeps-the-initial-marks-and-reference-plan
  (b* (((list & edge & reference) frame)
       (rom (acl2::stories260k-fixed-rom))
       (after (cadddr (s03-sampled-hold-frame-after-pins pins frame)))
       (tx (acl2::s03-sampled-decoded-transaction rom reference))
       (age (acl2::tp-get :age reference)))
    (implies (and (natp edge) (natp age) (consp (acl2::tp-get :plan reference))
                  (not (acl2::tp-get :tx reference))
                  (acl2::s03-sampled-latched-transaction-matches-p rom reference)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom reference)
                  (<= (+ age (len pins)) (1- (acl2::tp-slot (car tx)))))
      (and (equal (s03-released-core-history-marks pins frame marks) (cons t marks))
           (equal (acl2::tp-get :plan after) (acl2::tp-get :plan reference))
           (equal (acl2::tp-get :tape after) (acl2::tp-get :tape reference))
           (not (acl2::tp-get :tx after)))))
  :hints (("Goal"
           :induct (s03-induct-on-slot-frames-and-marks pins frame marks)
           :in-theory (union-theories '((:induction s03-induct-on-slot-frames-and-marks)
                                        s03-released-core-history-marks s03-sampled-hold-frame-after-pins
                                        acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        len nfix natp endp car-cons cdr-cons
                                        (:e equal) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-nonempty-within-slot-prefix-has-time-for-its-first-clock-before-retirement
                            (age (acl2::tp-get :age (cadddr frame)))
                            (last-age (1- (acl2::tp-slot
                                           (car (acl2::s03-sampled-decoded-transaction
                                                  (acl2::stories260k-fixed-rom) (cadddr frame)))))))
                 (:instance s03-the-released-binary-slot-step-preserves-the-plan-tape-and-marks-before-retirement
                            (pin (car pins)))
                 (:instance s03-the-first-four-hold-frame-fields-are-the-paired-observer-step (pin (car pins)))))))
