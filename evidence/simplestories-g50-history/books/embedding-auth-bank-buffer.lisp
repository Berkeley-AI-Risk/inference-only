(in-package "SV")

(include-book "embedding-auth-bank-capture"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-auth-bank-reply-clock (reply k envs outs)
  (and (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
       (equal (fq468-auth-bank-pin reply 'phase-seen k outs) 9)
       (equal (fq468-auth-bank-pin reply 'fault-seen k outs) 0)
       (equal (fq468-auth-bank-pin reply 'rise-fault-seen (+ 1 k) outs) 0)
       (equal (fq468-auth-bank-pin reply 'error-seen k outs) 0)
       (equal (fq468-auth-bank-pin reply 'assign-seen k outs) 0)
       (equal (fq468-auth-bank-pin reply 'cancel-seen k outs) 0)))

(defund fq468-auth-bank-stall-clock (reply storage reply-constraints storage-constraints k envs outs)
  (and (fq468-clock reply-constraints k envs outs)
       (fq468-clock storage-constraints k envs outs)
       (fq468-auth-bank-reply-clock reply k envs outs)
       (equal (fq468-auth-bank-pin reply 'ready-seen k outs) 0)
       (equal (fq468-auth-bank-pin reply 'admit-seen k outs) 0)
       (equal (fq468-auth-bank-pin storage 'load-seen k outs) 0)))

(defun fq468-auth-bank-stall-window (n reply storage reply-constraints storage-constraints k envs outs)
  (if (zp n)
      t
    (and (fq468-auth-bank-stall-clock reply storage reply-constraints storage-constraints k envs outs)
         (fq468-auth-bank-stall-window (1- n) reply storage reply-constraints storage-constraints
                                      (+ 2 k) envs outs))))

(local (defthm fq468-auth-bank-buffer-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defmacro fq468-prove-bank-buffer-retention (bank)
  (let* ((suffix (str::natstr bank))
         (reply (intern-in-package-of-symbol
                 (concatenate 'string "FQ468-AUTH-BANK-REPLY-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (reply-constraints (intern-in-package-of-symbol
                             (concatenate 'string "FQ468-AUTH-BANK-REPLY-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (storage (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-AUTH-BANK-STORAGE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (storage-constraints (intern-in-package-of-symbol
                               (concatenate 'string "FQ468-AUTH-BANK-STORAGE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (gate (intern-in-package-of-symbol
                (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (gate-constraints (intern-in-package-of-symbol
                            (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (load-edge (intern-in-package-of-symbol
                     (concatenate 'string "FQ468-G50-ACCEPTED-WEIGHT-READ-CAPTURES-PAGE-WORD-BANK-" suffix) 'fq468))
         (reply-edge (intern-in-package-of-symbol
                      (concatenate 'string "FQ468-G50-READY-WEIGHT-BANK-UPDATES-REPLY-" suffix) 'fq468))
         (hold-edge (intern-in-package-of-symbol
                     (concatenate 'string "FQ468-G50-DISABLED-READ-HOLDS-THE-LATCH-BANK-" suffix) 'fq468))
         (stall (intern-in-package-of-symbol
                 (concatenate 'string "FQ468-AUTH-BUFFERED-WORD-HOLDS-ACROSS-ONE-STALL-BANK-" suffix) 'fq468))
         (capture (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-G50-ACCEPTED-BANK-READ-STARTS-A-VALID-BUFFERED-WORD-" suffix) 'fq468))
         (history (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-G50-VALID-BANK-REPLY-SURVIVES-QUALIFIED-STALLS-" suffix) 'fq468)))
    `(progn
       (defthm ,capture
         (let* ((outs (fq468-outputs envs initst))
                (reply (,reply)) (gate (,gate)) (storage (,storage))
                (word (fq468-auth-bank-pin gate 'word-seen k outs))
                (page (fq468-auth-bank-pin storage 'page-seen k outs)))
           (implies (and (fq468-clock (,gate-constraints) k envs outs)
                         (fq468-clock (,reply-constraints) k envs outs)
                         (fq468-clock (,storage-constraints) k envs outs)
                         (fq468-auth-bank-reply-clock reply k envs outs)
                         (fq468-auth-bank-readable-word gate storage k outs))
                    (and (equal (fq468-auth-bank-pin reply 'buffered-seen (+ 2 k) outs) 1)
                         (equal (fq468-auth-bank-pin reply 'word-seen (+ 2 k) outs)
                                (fq468-auth-bank-cell word page)))))
         :hints (("Goal"
                  :use (fq468-auth-bank-buffer-phase-indices ,load-edge
                        (:instance ,reply-edge (base-cycle k) (base-cycle+1 (+ k 1)) (base-cycle+2 (+ k 2))))
                  :in-theory (e/d (fq468-auth-bank-reply-clock fq468-auth-bank-readable-word fq468-auth-bank-pin
                                   fq468-clock fq468-outputs ,reply ,storage ,gate)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   fq468-auth-bank-cell unsigned-byte-p unsigned-4vec-p))
                  :do-not-induct t))
         :rule-classes nil)
       (local (defthm ,stall
         (let* ((outs (fq468-outputs envs initst))
                (reply (,reply))
                (word (fq468-auth-bank-pin reply 'word-seen k outs)))
           (implies (and (fq468-auth-bank-stall-clock reply (,storage) (,reply-constraints) (,storage-constraints)
                                                       k envs outs)
                         (equal (fq468-auth-bank-pin reply 'buffered-seen k outs) 1)
                         (unsigned-byte-p 256 word))
                    (and (equal (fq468-auth-bank-pin reply 'buffered-seen (+ 2 k) outs) 1)
                         (equal (fq468-auth-bank-pin reply 'word-seen (+ 2 k) outs) word))))
         :hints (("Goal"
                  :use (fq468-auth-bank-buffer-phase-indices
                        (:instance ,reply-edge (base-cycle k) (base-cycle+1 (+ k 1)) (base-cycle+2 (+ k 2)))
                        (:instance ,hold-edge (base-cycle k) (base-cycle+2 (+ k 2))))
                  :in-theory (e/d (fq468-auth-bank-stall-clock fq468-auth-bank-reply-clock
                                   fq468-auth-bank-pin fq468-clock fq468-outputs ,reply ,storage)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   unsigned-byte-p))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,history
         (let* ((outs (fq468-outputs envs initst))
                (reply (,reply)) (end (fq468-after-clocks n k))
                (word (fq468-auth-bank-pin reply 'word-seen k outs)))
           (implies (and (fq468-auth-bank-stall-window n reply (,storage) (,reply-constraints) (,storage-constraints)
                                                        k envs outs)
                         (equal (fq468-auth-bank-pin reply 'buffered-seen k outs) 1)
                         (unsigned-byte-p 256 word))
                    (and (equal (fq468-auth-bank-pin reply 'buffered-seen end outs) 1)
                         (equal (fq468-auth-bank-pin reply 'word-seen end outs) word))))
         :hints (("Goal" :induct (fq468-auth-bank-stall-window n (,reply) (,storage)
                                   (,reply-constraints) (,storage-constraints) k envs (fq468-outputs envs initst))
                  :in-theory (e/d (fq468-auth-bank-stall-window fq468-after-clocks)
                                  (fq468-outputs fq468-auth-bank-pin fq468-auth-bank-stall-clock unsigned-byte-p))
                  :do-not '(generalize eliminate-destructors))
                 ("Subgoal *1/2" :use ,stall))
         :rule-classes nil))))

(fq468-prove-bank-buffer-retention 0)
(fq468-prove-bank-buffer-retention 1)
(fq468-prove-bank-buffer-retention 2)
(fq468-prove-bank-buffer-retention 3)
