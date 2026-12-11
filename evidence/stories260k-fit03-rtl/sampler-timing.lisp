(in-package "SV")
(include-book "sampler-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-sampler-clocks-left (phase row bit-index)
  (case phase
    (1 (+ 1090 (* 4 (- 512 (nfix row)))))
    (2 (+ 1089 (* 4 (- 512 (nfix row)))))
    (3 (+ 1088 (* 4 (- 512 (nfix row)))))
    (4 (+ 1087 (* 4 (- 512 (nfix row)))))
    (5 1090)
    (6 1089)
    (7 (+ 1024 (- 64 (nfix bit-index))))
    (8 (* 2 (- 512 (nfix row))))
    (9 (1- (* 2 (- 512 (nfix row)))))
    (otherwise 0)))

(defun s03-sampler-timing-state-p (regs)
  (and (unsigned-byte-p 4 (car regs))
       (unsigned-byte-p 9 (cadr regs))
       (unsigned-byte-p 6 (caddr regs))))

(defconst *s03-sampler-timing-equations*
  (s03-sampler-rising-equations '("phase" "row" "bit_index")))

(defun s03-sampler-timing-clock (phase row bit-index)
  (svexlist-eval *s03-sampler-timing-equations*
    (s03-live-sampler-env phase (list (cons "row" row) (cons "bit_index" bit-index)))))

(defun s03-sampler-timing-step-regs (regs)
  (s03-sampler-timing-clock (car regs) (cadr regs) (caddr regs)))

(defun s03-sampler-remaining (regs)
  (s03-sampler-clocks-left (car regs) (cadr regs) (caddr regs)))

(defun s03-sampler-timing-next (phase row bit-index)
  (list (case phase
          (1 2) (2 3) (3 4) (4 (if (equal row 511) 5 1)) (5 6) (6 7)
          (7 (if (equal bit-index 63) 8 7)) (8 9) (9 (if (equal row 511) 0 8))
          (otherwise 0))
        (cond ((or (equal phase 4) (equal phase 9)) (if (equal row 511) 0 (1+ row)))
              ((and (equal phase 7) (equal bit-index 63)) 0)
              (t row))
        (cond ((equal phase 6) 0)
              ((equal phase 7) (if (equal bit-index 63) 0 (1+ bit-index)))
              (t bit-index))))

(fgl::def-fgl-thm stories260k-fit03-sampler-live-clock-timing-transition
  (implies (and (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row)
                (unsigned-byte-p 6 bit-index))
           (equal (s03-sampler-timing-clock phase row bit-index)
                  (s03-sampler-timing-next phase row bit-index)))
  :rule-classes nil)

(local (defthmd s03-timing-next-decreases-count
  (implies (and (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row)
                (unsigned-byte-p 6 bit-index)
                (< 0 (s03-sampler-clocks-left phase row bit-index)))
           (and (s03-sampler-timing-state-p (s03-sampler-timing-next phase row bit-index))
                (equal (s03-sampler-remaining (s03-sampler-timing-next phase row bit-index))
                       (1- (s03-sampler-clocks-left phase row bit-index)))))
  :hints (("Goal" :in-theory (enable s03-sampler-clocks-left unsigned-byte-p integer-range-p)))))

(defconst *s03-sampler-entry-equations*
  (s03-sampler-rising-equations '("phase" "row" "bit_index" "total")))

(fgl::def-fgl-thm stories260k-fit03-sampler-final-score-arms-the-countdown
  (implies (unsigned-byte-p 6 bit-index)
    (let* ((env (list* (cons "score_write" 1)
                      (cons "score_index" 511)
                      (s03-live-sampler-env 0 (list (cons "bit_index" bit-index)))))
           (next (svexlist-eval *s03-sampler-entry-equations* env)))
      (equal next (list 1 0 bit-index 0))))
  :rule-classes nil)

(defthm stories260k-fit03-sampler-entry-has-3138-clocks-left
  (equal (s03-sampler-clocks-left 1 0 bit-index) 3138)
  :hints (("Goal" :in-theory (enable s03-sampler-clocks-left)))
  :rule-classes nil)

(defthm stories260k-fit03-sampler-last-clock-is-the-terminal-crossing
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 bit-index))
           (equal (equal (s03-sampler-clocks-left phase row bit-index) 1)
                  (and (equal phase 9) (equal row 511))))
  :hints (("Goal" :in-theory (enable s03-sampler-clocks-left unsigned-byte-p integer-range-p)))
  :rule-classes nil)

(defun s03-sampler-timing-run (clocks regs)
  (if (zp clocks) regs
    (s03-sampler-timing-run (1- clocks) (s03-sampler-timing-step-regs regs))))

(local (defthmd s03-sampler-timing-step
  (implies (and (s03-sampler-timing-state-p regs) (< 0 (s03-sampler-remaining regs)))
           (and (s03-sampler-timing-state-p (s03-sampler-timing-step-regs regs))
                (equal (s03-sampler-remaining (s03-sampler-timing-step-regs regs))
                       (1- (s03-sampler-remaining regs)))))
  :hints (("Goal" :use ((:instance stories260k-fit03-sampler-live-clock-timing-transition
                          (phase (car regs)) (row (cadr regs)) (bit-index (caddr regs)))
                         (:instance s03-timing-next-decreases-count
                          (phase (car regs)) (row (cadr regs)) (bit-index (caddr regs))))
           :in-theory (e/d (s03-sampler-timing-state-p s03-sampler-remaining s03-sampler-timing-step-regs)
                           (s03-sampler-timing-clock s03-sampler-timing-next))))))

(defthm stories260k-fit03-sampler-every-uncancelled-timing-prefix-has-the-exact-clocks-left
  (implies (and (natp clocks) (s03-sampler-timing-state-p regs)
                (<= clocks (s03-sampler-remaining regs)))
           (let ((next (s03-sampler-timing-run clocks regs)))
             (and (s03-sampler-timing-state-p next)
                  (equal (s03-sampler-remaining next)
                         (- (s03-sampler-remaining regs) clocks)))))
  :hints (("Goal" :induct (s03-sampler-timing-run clocks regs)
           :in-theory (e/d (s03-sampler-timing-step)
                           (s03-sampler-timing-state-p s03-sampler-remaining s03-sampler-timing-step-regs))))
  :rule-classes nil)
