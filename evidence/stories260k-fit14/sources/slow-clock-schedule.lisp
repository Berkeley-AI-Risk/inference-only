(in-package "ACL2")

(defun m5d-slow-age-clock (terminal busy valid count issue consume)
  (cond ((and (equal busy 0) (equal valid 0) issue) (list 1 0 0))
        ((and (equal busy 1) (equal count terminal)) (list 0 1 count))
        ((equal busy 1) (list 1 0 (1+ count)))
        ((and (equal valid 1) consume) (list 0 0 count))
        (t (list busy valid count))))

(defun m5d-slow-age-status (digits active age busy valid count)
  (if (and active (< 2 age))
      (let ((progress (- age 3)))
        (if (< progress digits)
            (and (equal busy 1) (equal valid 0) (equal count progress))
          (and (equal busy 0) (equal valid 1) (equal count (1- digits)))))
    (and (equal busy 0) (equal valid 0))))

(defthm m5d-slow-age-status-is-legal-and-ready-at-issue
  (implies (m5d-slow-age-status digits active age busy valid count)
     (and (bitp busy) (bitp valid)
          (not (and (equal busy 1) (equal valid 1)))
          (implies (and active (equal age 2)) (and (equal busy 0) (equal valid 0)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable m5d-slow-age-status bitp))))

(defthm m5d-slow-age-status-holds-the-response-at-retirement
  (implies (and (posp digits) (<= digits 124)
                (m5d-slow-age-status digits t 127 busy valid count))
           (and (equal busy 0) (equal valid 1) (equal count (1- digits))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable m5d-slow-age-status))))

(defthm m5d-slow-age-status-advances-one-clock-before-retirement
  (implies (and (posp digits) (natp age) (< age 127)
                (m5d-slow-age-status digits t age busy valid count))
    (let ((next (m5d-slow-age-clock (1- digits) busy valid count (equal age 2) nil)))
      (m5d-slow-age-status digits t (1+ age) (car next) (cadr next) (caddr next))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable m5d-slow-age-status m5d-slow-age-clock)
                  :do-not-induct t)))

(defthm m5d-slow-age-status-is-idle-after-retirement-and-other-instructions
  (implies (and (posp digits) (<= digits 124)
                (m5d-slow-age-status digits active age busy valid count)
                (or (not active) (equal age 127)))
    (let ((next (m5d-slow-age-clock (1- digits) busy valid count nil active)))
      (m5d-slow-age-status digits next-active 0 (car next) (cadr next) (caddr next))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable m5d-slow-age-status m5d-slow-age-clock)
                  :do-not-induct t)))

(defthm m5d-slow-machine-counter-is-bounded-on-each-running-digit
  (implies (and (posp digits) (natp age)
                (m5d-slow-age-status digits active age 1 valid count))
    (and (natp count) (< count digits)
         (implies (not (equal count (1- digits))) (< (1+ count) digits))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable m5d-slow-age-status) :do-not-induct t)))
