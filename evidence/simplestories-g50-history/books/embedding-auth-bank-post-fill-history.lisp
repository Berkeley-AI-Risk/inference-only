(in-package "SV")

(include-book "embedding-auth-bank-post-fill-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-cell-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-bank-post-fill-clock (map constraints write-map write-constraints k envs outs)
  (let ((phase (fq468-auth-bank-pin map 'phase-seen k outs))
        (count (fq468-auth-bank-pin map 'count-seen k outs)))
    (and (fq468-clock constraints k envs outs)
         (fq468-clock write-constraints k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (unsigned-byte-p 4 phase) (<= 2 phase) (<= phase 9)
         (equal (fq468-auth-bank-pin map 'rise-phase-seen (+ 1 k) outs) phase)
         (equal (fq468-auth-bank-pin map 'assign-seen k outs) 0)
         (equal (fq468-auth-bank-pin map 'rise-assign-seen (+ 1 k) outs) 0)
         (unsigned-byte-p 11 (fq468-auth-bank-pin map 'page-seen k outs))
         (unsigned-byte-p 8 (fq468-auth-bank-pin map 'limit-seen k outs))
         (unsigned-byte-p 8 count) (implies (equal phase 2) (< count 128))
         (equal (fq468-auth-bank-pin write-map 'rise-count-seen (+ 1 k) outs) count)
         (unsigned-4vec-p 32768 (fq468-auth-bank-pin write-map 'page-seen k outs)))))

(defund fq468-bank-post-fill-slot (map row k outs)
  (let ((limit (fq468-auth-bank-pin map 'limit-seen k outs))
        (count (fq468-auth-bank-pin map 'count-seen k outs)))
    (and (unsigned-byte-p 7 row) (< row limit) (<= limit count) (<= count 128))))

(defun fq468-bank-post-fill-window (n map constraints write-map write-constraints k envs outs)
  (if (zp n)
      t
    (and (fq468-bank-post-fill-clock map constraints write-map write-constraints k envs outs)
         (fq468-bank-post-fill-window (1- n) map constraints write-map write-constraints (+ 2 k) envs outs))))

(local (defthm fq468-bank-post-fill-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-bank-cell-hold-window-at-one-clock
  (equal (fq468-bank-cell-hold-window 1 map constraints row k envs outs)
         (fq468-bank-cell-hold-clock map constraints row k envs outs))
  :hints (("Goal"
           :expand ((fq468-bank-cell-hold-window 1 map constraints row k envs outs)
                    (fq468-bank-cell-hold-window 0 map constraints row (+ 2 k) envs outs))
           :in-theory (disable fq468-bank-cell-hold-clock)))))

(local (defthm fq468-bank-cell-after-one-clock
  (equal (fq468-after-clocks 1 k) (+ 2 k))
  :hints (("Goal" :expand ((fq468-after-clocks 1 k) (fq468-after-clocks 0 (+ 2 k)))))))

(defmacro fq468-prove-bank-post-fill-history (bank)
  (let* ((suffix (str::natstr bank))
         (map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-POST-FILL-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-POST-FILL-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (write-map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (write-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (control (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-POST-FILL-KEEPS-ITS-PAGE-AND-ONLY-PADDING-WRITES-" suffix) 'fq468))
         (hold (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-CELL-SURVIVES-QUALIFIED-HOLD-CLOCKS-" suffix) 'fq468))
         (clock (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-POST-FILL-CLOCK-HOLDS-ITS-LOADED-SLOT-" suffix) 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-POST-FILL-CLOCK-KEEPS-THE-LOADED-CELL-" suffix) 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-LOADED-BANK-WORD-AND-PAGE-SURVIVE-PADDING-AND-VERIFICATION-" suffix) 'fq468)))
    `(progn
       (local (defthm ,clock
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (fq468-bank-post-fill-clock (,map) (,constraints) (,write-map) (,write-constraints) k envs outs)
                         (fq468-bank-post-fill-slot (,map) row k outs))
                    (and (fq468-bank-cell-hold-clock (,write-map) (,write-constraints) row k envs outs)
                         (fq468-bank-post-fill-slot (,map) row (+ 2 k) outs)
                         (equal (fq468-auth-bank-pin (,map) 'page-seen (+ 2 k) outs)
                                (fq468-auth-bank-pin (,map) 'page-seen k outs))
                         (equal (fq468-auth-bank-pin (,map) 'limit-seen (+ 2 k) outs)
                                (fq468-auth-bank-pin (,map) 'limit-seen k outs)))))
         :hints (("Goal"
                  :use (fq468-bank-post-fill-indices
                        (:instance ,control (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (fq468-bank-post-fill-clock fq468-bank-post-fill-slot fq468-bank-cell-hold-clock
                                   fq468-auth-bank-pin fq468-outputs fq468-clock ,map ,write-map unsigned-byte-p)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   unsigned-4vec-p loghead logtail floor oddp))
                  :do-not-induct t))
         :rule-classes nil))
       (local (defthm ,step
         (let* ((outs (fq468-outputs envs initst))
                (word (fq468-auth-bank-cell row (fq468-auth-bank-pin (,write-map) 'page-seen k outs))))
           (implies (and (fq468-bank-post-fill-clock (,map) (,constraints) (,write-map) (,write-constraints) k envs outs)
                         (fq468-bank-post-fill-slot (,map) row k outs) (integerp word))
                    (and (fq468-bank-post-fill-slot (,map) row (+ 2 k) outs)
                         (equal (fq468-auth-bank-pin (,map) 'page-seen (+ 2 k) outs)
                                (fq468-auth-bank-pin (,map) 'page-seen k outs))
                         (equal (fq468-auth-bank-pin (,map) 'limit-seen (+ 2 k) outs)
                                (fq468-auth-bank-pin (,map) 'limit-seen k outs))
                         (equal (fq468-auth-bank-cell row (fq468-auth-bank-pin (,write-map) 'page-seen (+ 2 k) outs)) word))))
         :hints (("Goal"
                  :use (,clock (:instance ,hold (n 1)))
                  :in-theory (e/d (fq468-bank-cell-hold-window-at-one-clock fq468-bank-cell-after-one-clock)
                                  (fq468-outputs fq468-auth-bank-pin fq468-auth-bank-cell fq468-bank-cell-hold-clock
                                   fq468-bank-cell-hold-window fq468-after-clocks
                                   fq468-bank-post-fill-clock fq468-bank-post-fill-slot))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,history
         (let* ((outs (fq468-outputs envs initst))
                (word (fq468-auth-bank-cell row (fq468-auth-bank-pin (,write-map) 'page-seen k outs)))
                (end (fq468-after-clocks n k)))
           (implies (and (fq468-bank-post-fill-window n (,map) (,constraints) (,write-map) (,write-constraints) k envs outs)
                         (fq468-bank-post-fill-slot (,map) row k outs) (integerp word))
                    (and (fq468-bank-post-fill-slot (,map) row end outs)
                         (equal (fq468-auth-bank-pin (,map) 'page-seen end outs)
                                (fq468-auth-bank-pin (,map) 'page-seen k outs))
                         (equal (fq468-auth-bank-pin (,map) 'limit-seen end outs)
                                (fq468-auth-bank-pin (,map) 'limit-seen k outs))
                         (equal (fq468-auth-bank-cell row (fq468-auth-bank-pin (,write-map) 'page-seen end outs)) word))))
         :hints (("Goal"
                  :induct (fq468-bank-post-fill-window n (,map) (,constraints) (,write-map) (,write-constraints)
                                                      k envs (fq468-outputs envs initst))
                  :in-theory (e/d (fq468-bank-post-fill-window fq468-after-clocks)
                                  (fq468-outputs fq468-auth-bank-pin fq468-auth-bank-cell
                                   fq468-bank-post-fill-clock fq468-bank-post-fill-slot))
                  :do-not '(generalize eliminate-destructors))
                 ("Subgoal *1/2" :use ,step :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-bank-post-fill-history 0)
(fq468-prove-bank-post-fill-history 1)
(fq468-prove-bank-post-fill-history 2)
(fq468-prove-bank-post-fill-history 3)
