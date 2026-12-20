(in-package "SV")

(include-book "embedding-auth-bank-service-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-auth-service-takes-bank-reply (bank service constraints k envs outs)
  (let ((pending (fq468-auth-bank-pin service 'pending-seen k outs)))
    (and (fq468-clock constraints k envs outs)
         (equal (fq468-auth-bank-pin service 'lock-seen k outs) 1)
         (equal (fq468-auth-bank-pin service 'fault-seen k outs) 0)
         (unsigned-byte-p 6 pending) (< 0 pending)
         (equal (fq468-auth-bank-pin service 'source-seen k outs) bank)
         (equal (fq468-auth-bank-pin service 'ready-seen k outs) 1)
         (equal (fq468-auth-bank-pin service 'phase-seen k outs) 9)
         (equal (fq468-auth-bank-pin service 'bank-fault-seen k outs) 0))))

(local (defthm fq468-auth-bank-service-low-sample-has-no-override
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(defmacro fq468-prove-bank-transport-history (bank)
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
         (service (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-AUTH-BANK-SERVICE-EDGE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (service-constraints (intern-in-package-of-symbol
                               (concatenate 'string "FQ468-AUTH-BANK-SERVICE-EDGE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (start (intern-in-package-of-symbol
                 (concatenate 'string "FQ468-G50-ACCEPTED-BANK-READ-STARTS-A-VALID-BUFFERED-WORD-" suffix) 'fq468))
         (hold (intern-in-package-of-symbol
                (concatenate 'string "FQ468-G50-VALID-BANK-REPLY-SURVIVES-QUALIFIED-STALLS-" suffix) 'fq468))
         (consume (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-G50-SERVICE-TAKES-ITS-TAGGED-BANK-REGISTER-" suffix) 'fq468))
         (endpoint (intern-in-package-of-symbol
                    (concatenate 'string "FQ468-A-QUALIFIED-BANK-REPLY-REACHES-THE-SERVICE-" suffix) 'fq468))
         (delivery (intern-in-package-of-symbol
                    (concatenate 'string "FQ468-G50-BANK-READ-DELIVERS-ITS-ADDRESSED-WORD-" suffix) 'fq468)))
    `(progn
       (local (defthm ,endpoint
         (let* ((outs (fq468-outputs envs initst))
                (service (,service)) (reply (,reply))
                (word (fq468-auth-bank-pin reply 'word-seen k outs)))
           (implies (and (fq468-auth-service-takes-bank-reply ,bank service (,service-constraints) k envs outs)
                         (equal (fq468-auth-bank-pin reply 'buffered-seen k outs) 1)
                         (unsigned-byte-p 256 word))
                    (and (equal (fq468-auth-bank-pin service 'transfer k outs) 1)
                         (equal (fq468-auth-bank-pin service 'delivered-word k outs) word))))
         :hints (("Goal"
                  :use ((:instance ,consume (base-cycle k))
                        (:instance fq468-auth-bank-service-low-sample-has-no-override (samples (nthcdr k envs))))
                  :in-theory (e/d (fq468-auth-service-takes-bank-reply fq468-auth-bank-pin fq468-clock
                                   fq468-outputs ,service ,reply)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   acl2::take-of-1 svex-envlists-ovtestsimilar-is-an-equivalence
                                   lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval unsigned-byte-p))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,delivery
         (let* ((outs (fq468-outputs envs initst))
                (gate (,gate)) (storage (,storage)) (reply (,reply)) (service (,service))
                (end (fq468-after-clocks n (+ 2 k)))
                (word (fq468-auth-bank-cell (fq468-auth-bank-pin gate 'word-seen k outs)
                                           (fq468-auth-bank-pin storage 'page-seen k outs))))
           (implies (and (fq468-clock (,gate-constraints) k envs outs)
                         (fq468-clock (,reply-constraints) k envs outs)
                         (fq468-clock (,storage-constraints) k envs outs)
                         (fq468-auth-bank-readable-word gate storage k outs)
                         (fq468-auth-bank-reply-clock reply k envs outs)
                         (unsigned-byte-p 256 word)
                         (fq468-auth-bank-stall-window n reply storage (,reply-constraints) (,storage-constraints)
                                                      (+ 2 k) envs outs)
                         (fq468-auth-service-takes-bank-reply ,bank service (,service-constraints) end envs outs))
                    (and (equal (fq468-auth-bank-pin service 'transfer end outs) 1)
                         (equal (fq468-auth-bank-pin service 'delivered-word end outs) word))))
         :hints (("Goal"
                  :use (,start (:instance ,hold (k (+ 2 k)))
                        (:instance ,endpoint (k (fq468-after-clocks n (+ 2 k)))))
                  :in-theory (disable fq468-outputs fq468-clock fq468-auth-bank-pin fq468-after-clocks
                                      fq468-auth-bank-readable-word fq468-auth-bank-reply-clock
                                      fq468-auth-bank-stall-window fq468-auth-service-takes-bank-reply
                                      fq468-auth-bank-cell unsigned-byte-p)
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-bank-transport-history 0)
(fq468-prove-bank-transport-history 1)
(fq468-prove-bank-transport-history 2)
(fq468-prove-bank-transport-history 3)
