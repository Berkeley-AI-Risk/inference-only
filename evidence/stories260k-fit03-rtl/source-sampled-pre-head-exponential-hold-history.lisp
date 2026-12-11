(in-package "SV")
(include-book "source-sampled-pre-head-exponential-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-hold-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-a-related-pre-head-hold-or-retirement-clock-preserves-the-saved-exponential-response
  (b* (((list prior & & sampled) frame)
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-working-hold-command-frame-p frame)
                  (s03-matched-sampled-hold-frame-p frame cursor tail marks idle)
                  (natp age) (<= 3 age)
                  (equal (car pin) 1) (bitp (cadr pin))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s03-saved-exponential-response-is-safe-p prior))
      (s03-saved-exponential-response-is-safe-p (car (s03-sampled-hold-frame-step pin frame)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                            (prior (car frame)) (edge (cadr frame)) (sampled (cadddr frame))
                            (tx-cursor (cadddr (cddddr frame))))
                 (:instance stories260k-fit03-a-released-pre-head-clock-outside-the-two-lookup-requests-keeps-the-exponential-response-safe
                            (prior (car frame)))
                 (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                            (prior (car frame)) (pins pin) (edge (cadr frame)) (ghost (caddr frame)))
                 s03-the-first-four-hold-frame-fields-are-the-paired-observer-step)
           :in-theory (union-theories '(s03-working-hold-command-frame-p s03-matched-sampled-hold-frame-p
                                        s03-trained-work-edge car-cons cdr-cons (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defun s03-induct-over-the-released-exponential-hold-history (pins frame age)
  (if (endp pins) (list frame age)
    (s03-induct-over-the-released-exponential-hold-history
      (cdr pins) (s03-sampled-hold-frame-step (car pins) frame) (1+ age)))))

(local (defthmd s03-a-nonempty-exponential-hold-prefix-has-the-age-budget-for-its-first-and-remaining-clocks
  (implies (and (consp pins) (natp age) (<= 3 age) (<= (+ age (len pins)) last-age))
    (and (< age last-age) (natp (1+ age)) (<= 3 (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) last-age)))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-an-integer-clock-age-below-an-integer-bound-can-advance-once
  (implies (and (natp age) (integerp bound) (< age bound))
    (<= (+ 1 age) bound))))

(local (defthmd s03-one-related-hold-pin-preserves-the-arithmetic-command-frames-and-exponential-response
  (b* (((list prior edge & sampled) frame)
       (next (s03-sampled-hold-frame-step pin frame))
       (rom (acl2::stories260k-fixed-rom)))
    (implies (and (s03-working-hold-command-frame-p frame)
                  (s03-matched-sampled-hold-frame-p frame (list 1 0 pc age i j k ell pos limit) tail marks idle)
                  (natp age) (<= 3 age)
                  (< age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
                  (acl2::tp-pins-p (list pin))
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (list pin) edge rom sampled)
                  (s03-saved-exponential-response-is-safe-p prior))
      (and (s03-working-hold-command-frame-p next)
           (s03-matched-sampled-hold-frame-p next (list 1 0 pc (1+ age) i j k ell pos limit) tail marks idle)
           (s03-saved-exponential-response-is-safe-p (car next)))))
  :hints (("Goal"
           :use (s03-a-related-pre-head-hold-or-retirement-clock-preserves-the-saved-exponential-response
                 (:instance s03-an-integer-clock-age-below-an-integer-bound-can-advance-once
                            (bound (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
                 (:instance stories260k-fit03-the-related-command-and-arithmetic-state-refines-every-released-hold-prefix (pins (list pin))))
           :expand ((acl2::tp-pins-p (list pin))
                    (:free (index reference) (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                              (list pin) index (acl2::stories260k-fixed-rom) reference))
                    (s03-sampled-hold-frame-after-pins (list pin) frame)
                    (:free (next) (s03-sampled-hold-frame-after-pins nil next)))
           :in-theory (union-theories '(len endp car-cons cdr-cons acl2::commutativity-of-+
                                        (:e equal) (:e binary-+) (:e len))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-every-related-released-pre-head-hold-prefix-keeps-the-exponential-response-safe
  (b* (((list prior edge & sampled) frame)
       (rom (acl2::stories260k-fixed-rom))
       (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
    (implies (and (s03-working-hold-command-frame-p frame)
                  (s03-matched-sampled-hold-frame-p frame (list 1 0 pc age i j k ell pos limit) tail marks idle)
                  (natp age) (<= 3 age) (<= (+ age (len pins)) last-age)
                  (acl2::tp-pins-p pins)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom sampled)
                  (s03-saved-exponential-response-is-safe-p prior))
      (s03-saved-exponential-response-is-safe-p (car (s03-sampled-hold-frame-after-pins pins frame)))))
  :hints (("Goal"
           :induct (s03-induct-over-the-released-exponential-hold-history pins frame age)
           :in-theory (union-theories '(s03-sampled-hold-frame-after-pins
                                        acl2::tp-pins-p acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        s03-working-hold-command-frame-p natp nfix len endp car-cons cdr-cons
                                        (:induction s03-induct-over-the-released-exponential-hold-history)
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-one-related-hold-pin-preserves-the-arithmetic-command-frames-and-exponential-response
                            (pin (car pins)))
                 (:instance s03-the-first-four-hold-frame-fields-are-the-paired-observer-step (pin (car pins)))
                 (:instance s03-a-nonempty-exponential-hold-prefix-has-the-age-budget-for-its-first-and-remaining-clocks
                            (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))))))
