(in-package "SV")

(include-book "embedding-auth-bank-storage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-auth-bank-pin (probe-map name k outs)
  (lhs-eval-zx (cadr (hons-get name probe-map)) (nth k outs)))

(defund fq468-auth-bank-readable-word (gate storage k outs)
  (let ((word (fq468-auth-bank-pin gate 'word-seen k outs))
        (limit (fq468-auth-bank-pin gate 'limit-seen k outs))
        (buffered (fq468-auth-bank-pin gate 'buffered-seen k outs))
        (ready (fq468-auth-bank-pin gate 'ready-seen k outs))
        (page (fq468-auth-bank-pin storage 'page-seen k outs)))
    (and (equal (fq468-auth-bank-pin gate 'phase-seen k outs) 9)
         (equal (fq468-auth-bank-pin gate 'fault-seen k outs) 0)
         (equal (fq468-auth-bank-pin gate 'cancel-seen k outs) 0)
         (equal (fq468-auth-bank-pin gate 'begin-seen k outs) 0)
         (equal (fq468-auth-bank-pin gate 'request-seen k outs) 1)
         (unsigned-byte-p 8 limit) (unsigned-byte-p 7 word) (< word limit)
         (unsigned-byte-p 1 buffered) (unsigned-byte-p 1 ready)
         (or (equal buffered 0) (equal ready 1))
         (unsigned-4vec-p 32768 page)
         (integerp (fq468-auth-bank-cell word page)))))

(local (defthm fq468-auth-bank-read-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-auth-bank-read-sample-is-override-free
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(defmacro fq468-prove-addressed-bank-capture (bank)
  (let* ((suffix (str::natstr bank))
         (gate-map (intern-in-package-of-symbol
                    (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (gate-constraints (intern-in-package-of-symbol
                            (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (storage-map (intern-in-package-of-symbol
                       (concatenate 'string "FQ468-AUTH-BANK-STORAGE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (storage-constraints (intern-in-package-of-symbol
                               (concatenate 'string "FQ468-AUTH-BANK-STORAGE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (gate-edge (intern-in-package-of-symbol
                     (concatenate 'string "FQ468-G50-VERIFIED-WEIGHT-READ-GATE-BANK-" suffix) 'fq468))
         (storage-edge (intern-in-package-of-symbol
                        (concatenate 'string "FQ468-G50-READ-LATCH-LOADS-THE-ADDRESSED-WORD-BANK-" suffix) 'fq468))
         (joined (intern-in-package-of-symbol
                  (concatenate 'string "FQ468-G50-ACCEPTED-WEIGHT-READ-CAPTURES-PAGE-WORD-BANK-" suffix) 'fq468))
         (page `(fq468-auth-bank-pin (,storage-map) 'page-seen k (fq468-outputs envs initst))))
    `(defthm ,joined
       (let* ((outs (fq468-outputs envs initst))
              (gate (,gate-map)) (storage (,storage-map))
              (word (fq468-auth-bank-pin gate 'word-seen k outs))
              (page (fq468-auth-bank-pin storage 'page-seen k outs)))
         (implies (and (fq468-clock (,gate-constraints) k envs outs)
                       (fq468-clock (,storage-constraints) k envs outs)
                       (fq468-auth-bank-readable-word gate storage k outs))
                  (and (equal (fq468-auth-bank-pin gate 'read-fire k outs) 1)
                       (equal (fq468-auth-bank-pin gate 'read-error k outs) 0)
                       (equal (fq468-auth-bank-pin storage 'next-word (+ 2 k) outs)
                              (fq468-auth-bank-cell word page)))))
       :hints (("Goal"
                :use (fq468-auth-bank-read-phase-indices
                      (:instance fq468-auth-bank-read-sample-is-override-free (samples (nthcdr k envs)))
                      (:instance ,gate-edge (base-cycle k))
                      (:instance ,storage-edge (base-cycle k) (base-cycle+2 (+ 2 k))
                        (hi (4vec->upper ,page)) (lo (4vec->lower ,page)))
                      (:instance 4vec-elim (x ,page)))
                :in-theory (e/d (fq468-auth-bank-pin fq468-auth-bank-readable-word fq468-outputs fq468-clock
                                 ,gate-map ,storage-map unsigned-4vec-p)
                                (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                 acl2::take-of-1 svex-envlists-ovtestsimilar-is-an-equivalence
                                 lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                                 fq468-auth-bank-cell unsigned-byte-p 4vec 4vec-equal 4vec->upper 4vec->lower))
                :do-not-induct t))
       :rule-classes nil)))

(fq468-prove-addressed-bank-capture 0)
(fq468-prove-addressed-bank-capture 1)
(fq468-prove-addressed-bank-capture 2)
(fq468-prove-addressed-bank-capture 3)
