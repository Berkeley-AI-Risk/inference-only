(in-package "SV")
(include-book "source-sampled-pre-head-hold-prefix-boundaries"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-sampler-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-exact-threaded-hold-successor-is-the-configured-edge
  (equal (car (s03-sampled-hold-frame-step pin frame))
         (mv-nth 0 (s03-configured-source-edge (car frame) pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                            (pins (list pin))))
           :expand ((s03-sampled-hold-frame-after-pins (list pin) frame)
                    (:free (state) (s03-sampled-hold-frame-after-pins nil state))
                    (s03-service-state-after-pins (list pin) (car frame) (s260-source-configuration))
                    (:free (state) (s03-service-state-after-pins nil state (s260-source-configuration))))
           :in-theory (union-theories '(endp car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-matched-hold-clock-measures-physical-release-and-active-core
  (b* ((prior (car frame))
       (cursor (list 1 0 pc age i j k ell pos limit))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))
    (implies (and (s03-matched-sampled-hold-frame-p frame cursor tail marks idle)
                  (s03-sampled-hold-clock-released-with-matched-header-p pin frame))
      (and (s14-progress-domain (s03-pre-head-saved-cursor prior))
           (< (nth 2 (s03-pre-head-saved-cursor prior)) 98)
           (equal (car pin) 1)
           (equal (s03-head-contact "cancel" pre) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                            (prior (car frame)) (pins pin) (common (s260-source-configuration))
                            (sampled (cadddr frame)) (core-busy 1) (sampler-busy 0) (done 0) (winner 0)
                            (physical-wait (nth 9 (s03-measured-paths *s03-packet-inputs*
                              (mv-nth 1 (s03-configured-source-edge (car frame) pin (s260-source-configuration))))))))
           :in-theory (union-theories '(s03-matched-sampled-hold-frame-p
                                        s03-sampled-hold-clock-released-with-matched-header-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-arithmetic-hold-clock-with-time-left-advances-the-frame-one-age
  (implies (and (s03-matched-sampled-hold-frame-p frame (list 1 0 pc age i j k ell pos limit) tail marks idle)
                (s03-sampled-hold-clock-released-with-matched-header-p pin frame)
                (natp age) (<= 3 age)
                (<= (+ 1 age) (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
    (s03-matched-sampled-hold-frame-p (s03-sampled-hold-frame-step pin frame)
                                      (list 1 0 pc (+ 1 age) i j k ell pos limit) tail marks idle))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-released-hold-prefix-matches-the-sampled-service-and-reaches-its-exact-age
                            (pins (list pin))))
           :expand ((s03-sampled-hold-prefix-released-with-matched-headers-p (list pin) frame)
                    (:free (state) (s03-sampled-hold-prefix-released-with-matched-headers-p nil state))
                    (s03-sampled-hold-frame-after-pins (list pin) frame)
                    (:free (state) (s03-sampled-hold-frame-after-pins nil state)))
           :in-theory (union-theories '(len endp car-cons cdr-cons
                                        acl2::commutativity-of-+ (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-induct-over-physical-hold-frames (pins frame age)
  (if (endp pins) (list frame age)
    (s03-induct-over-physical-hold-frames (cdr pins) (s03-sampled-hold-frame-step (car pins) frame) (1+ age)))))

(local (defthmd s03-an-actual-nonempty-hold-prefix-has-the-budget-for-one-more-edge
  (implies (and (consp pins) (natp age) (<= 3 age) (<= (+ age (len pins)) bound))
    (and (<= (+ 1 age) bound) (natp (1+ age)) (<= 3 (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) bound)))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(defthmd stories260k-fit03-the-matched-hold-prefix-measures-physical-release-and-busy-on-each-actual-pin
  (let ((last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
        (common (s260-source-configuration))
        (prior (car frame)))
    (implies (and (s03-matched-sampled-hold-frame-p frame (list 1 0 pc age i j k ell pos limit) tail marks idle)
                  (natp age) (<= 3 age) (<= (+ age (len pins)) last-age)
                  (s03-sampled-hold-prefix-released-with-matched-headers-p pins frame))
      (and (s03-released-uncancelled-core-pin-prefix-p pins prior common)
           (s03-before-head-each-core-clock-is-busy-p pins prior common))))
  :hints (("Goal"
           :induct (s03-induct-over-physical-hold-frames pins frame age)
           :in-theory (union-theories '(s03-sampled-hold-prefix-released-with-matched-headers-p
                                        s03-released-uncancelled-core-pin-prefix-p s03-before-head-each-core-clock-is-busy-p
                                        s03-the-exact-threaded-hold-successor-is-the-configured-edge
                                        (:induction s03-induct-over-physical-hold-frames)
                                        len endp car-cons cdr-cons (:e binary-+) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-matched-hold-clock-measures-physical-release-and-active-core (pin (car pins)))
                 (:instance s03-the-arithmetic-hold-clock-with-time-left-advances-the-frame-one-age (pin (car pins)))
                 (:instance s03-an-actual-nonempty-hold-prefix-has-the-budget-for-one-more-edge
                            (bound (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))))))
