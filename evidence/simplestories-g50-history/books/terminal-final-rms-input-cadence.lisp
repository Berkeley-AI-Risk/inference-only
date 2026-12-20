(in-package "SV")

(include-book "terminal-final-rms-child-schedule" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-final-rms-consecutive-lane-ages (n age)
  (if (zp n)
      nil
    (cons age (fq468-final-rms-consecutive-lane-ages (1- n) (+ 34 age)))))

(defun fq468-final-rms-consecutive-input-schedule (n)
  (if (zp n)
      nil
    (append (acl2::ssv-repeat 33 nil)
            (cons t (fq468-final-rms-consecutive-input-schedule (1- n))))))

(local
 (defun fq468-final-rms-repeat-times-induct (n k)
   (if (zp n)
       k
     (fq468-final-rms-repeat-times-induct (1- n) (+ 2 k)))))

(local
 (defthm fq468-final-rms-repeated-quiet-clocks-advance-only-the-time
   (implies (and (natp n) (natp k))
            (and (equal (len (acl2::ssv-repeat n nil)) n)
                 (equal (fq468-final-rms-accepted-rows (append (acl2::ssv-repeat n nil) schedule))
                        (fq468-final-rms-accepted-rows schedule))
                 (equal (fq468-final-rms-scheduled-acceptance-clocks
                         (append (acl2::ssv-repeat n nil) schedule) k)
                        (fq468-final-rms-scheduled-acceptance-clocks schedule (+ k (* 2 n))))))
   :hints (("Goal"
            :induct (fq468-final-rms-repeat-times-induct n k)
            :in-theory (enable acl2::ssv-repeat)
            :do-not '(generalize eliminate-destructors)))))

(defthm fq468-final-rms-consecutive-input-schedule-counts-each-lane-once
  (implies (natp n)
           (and (equal (len (fq468-final-rms-consecutive-lane-ages n age)) n)
                (equal (len (fq468-final-rms-consecutive-input-schedule n)) (* 34 n))
                (equal (fq468-final-rms-accepted-rows (fq468-final-rms-consecutive-input-schedule n)) n)))
  :hints (("Goal" :induct (fq468-final-rms-consecutive-lane-ages n age)
           :in-theory (disable acl2::ssv-repeat))))

(defthm fq468-final-rms-consecutive-input-calendar-matches-the-computed-offer-clocks
  (implies (and (natp n) (natp prep) (natp age))
           (equal (fq468-final-rms-scheduled-acceptance-clocks
                   (fq468-final-rms-consecutive-input-schedule n)
                   (fq468-final-rms-lane-read-phase prep age))
                  (fq468-g50-final-rms-offer-calendar
                   (fq468-final-rms-consecutive-lane-ages n age) prep)))
  :hints (("Goal"
           :induct (fq468-final-rms-consecutive-lane-ages n age)
           :in-theory (e/d (fq468-final-rms-lane-read-phase)
                           (acl2::ssv-repeat)))
          ("Subgoal *1/2"
           :use ((:instance fq468-final-rms-repeated-quiet-clocks-advance-only-the-time
                            (n 33) (k (fq468-final-rms-lane-read-phase prep age))
                            (schedule (cons t (fq468-final-rms-consecutive-input-schedule (1- n))))))
           :do-not-induct t))
  :rule-classes nil)
