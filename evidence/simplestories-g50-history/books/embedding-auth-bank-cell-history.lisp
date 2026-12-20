(in-package "SV")

(include-book "embedding-auth-bank-write"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-capture"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-bank-cell-write-clock (map constraints row k envs outs)
  (let ((count (fq468-auth-bank-pin map 'count-seen k outs))
        (word (fq468-auth-bank-pin map 'word-seen k outs)))
    (and (fq468-clock constraints k envs outs)
         (equal (fq468-auth-bank-pin map 'write-seen k outs) 1)
         (equal (fq468-auth-bank-pin map 'rise-write-seen (+ 1 k) outs) 1)
         (equal (fq468-auth-bank-pin map 'rise-count-seen (+ 1 k) outs) count)
         (equal (fq468-auth-bank-pin map 'rise-word-seen (+ 1 k) outs) word)
         (unsigned-byte-p 8 count)
         (equal row (loghead 7 count))
         (unsigned-byte-p 256 word))))

(defund fq468-bank-cell-hold-clock (map constraints row k envs outs)
  (let ((write (fq468-auth-bank-pin map 'write-seen k outs))
        (count (fq468-auth-bank-pin map 'count-seen k outs)))
    (and (fq468-clock constraints k envs outs)
         (equal (fq468-auth-bank-pin map 'rise-write-seen (+ 1 k) outs) write)
         (equal (fq468-auth-bank-pin map 'rise-count-seen (+ 1 k) outs) count)
         (unsigned-byte-p 1 write) (unsigned-byte-p 8 count) (unsigned-byte-p 7 row)
         (or (equal write 0) (not (equal row (loghead 7 count))))
         (unsigned-4vec-p 32768 (fq468-auth-bank-pin map 'page-seen k outs)))))

(defun fq468-bank-cell-hold-window (n map constraints row k envs outs)
  (if (zp n)
      t
    (and (fq468-bank-cell-hold-clock map constraints row k envs outs)
         (fq468-bank-cell-hold-window (1- n) map constraints row (+ 2 k) envs outs))))

(local (defthm fq468-bank-cell-write-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defmacro fq468-prove-bank-cell-history (bank)
  (let* ((suffix (str::natstr bank))
         (map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (write (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-WRITE-UPDATES-ADDRESSED-CELL-" suffix) 'fq468))
         (hold (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-WRITE-PRESERVES-UNTOUCHED-CELL-" suffix) 'fq468))
         (write-step (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-WRITE-CLOCK-INSTALLS-THE-PORT-WORD-" suffix) 'fq468))
         (hold-step (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-CELL-HOLD-CLOCK-PRESERVES-ITS-WORD-" suffix) 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-CELL-SURVIVES-QUALIFIED-HOLD-CLOCKS-" suffix) 'fq468))
         (page `(fq468-auth-bank-pin (,map) 'page-seen k (fq468-outputs envs initst))))
    `(progn
       (defthm ,write-step
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-bank-cell-write-clock (,map) (,constraints) row k envs outs)
                    (equal (fq468-auth-bank-cell row (fq468-auth-bank-pin (,map) 'page-seen (+ 2 k) outs))
                           (fq468-auth-bank-pin (,map) 'word-seen k outs))))
         :hints (("Goal"
                  :use (fq468-bank-cell-write-indices
                        (:instance ,write (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (fq468-bank-cell-write-clock fq468-auth-bank-cell fq468-auth-bank-pin
                                   fq468-outputs fq468-clock ,map)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   unsigned-byte-p loghead 4vec-part-select))
                  :do-not-induct t))
         :rule-classes nil)
       (local (defthm ,hold-step
         (let* ((outs (fq468-outputs envs initst))
                (word (fq468-auth-bank-cell row (fq468-auth-bank-pin (,map) 'page-seen k outs))))
           (implies (and (fq468-bank-cell-hold-clock (,map) (,constraints) row k envs outs) (integerp word))
                    (equal (fq468-auth-bank-cell row (fq468-auth-bank-pin (,map) 'page-seen (+ 2 k) outs)) word)))
         :hints (("Goal"
                  :use (fq468-bank-cell-write-indices
                        (:instance ,hold (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                          (hi (4vec->upper ,page)) (lo (4vec->lower ,page)))
                        (:instance 4vec-elim (x ,page)))
                  :in-theory (e/d (fq468-bank-cell-hold-clock fq468-auth-bank-cell fq468-auth-bank-pin
                                   fq468-outputs fq468-clock ,map unsigned-4vec-p)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   unsigned-byte-p loghead 4vec-part-select 4vec 4vec-equal 4vec->upper 4vec->lower))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,history
         (let* ((outs (fq468-outputs envs initst))
                (word (fq468-auth-bank-cell row (fq468-auth-bank-pin (,map) 'page-seen k outs)))
                (end (fq468-after-clocks n k)))
           (implies (and (fq468-bank-cell-hold-window n (,map) (,constraints) row k envs outs) (integerp word))
                    (equal (fq468-auth-bank-cell row (fq468-auth-bank-pin (,map) 'page-seen end outs)) word)))
         :hints (("Goal"
                  :induct (fq468-bank-cell-hold-window n (,map) (,constraints) row k envs (fq468-outputs envs initst))
                  :in-theory (e/d (fq468-bank-cell-hold-window fq468-after-clocks)
                                  (fq468-outputs fq468-auth-bank-cell fq468-auth-bank-pin fq468-bank-cell-hold-clock))
                  :do-not '(generalize eliminate-destructors))
                 ("Subgoal *1/2" :use ,hold-step :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-bank-cell-history 0)
(fq468-prove-bank-cell-history 1)
(fq468-prove-bank-cell-history 2)
(fq468-prove-bank-cell-history 3)
