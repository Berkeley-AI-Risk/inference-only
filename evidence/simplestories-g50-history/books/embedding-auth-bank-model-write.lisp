(in-package "SV")

(include-book "embedding-auth-bank-ddr-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-ddr-model-return"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-cell-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-bank-write-samples-agree (write-map k outs)
  (and (equal (fq468-auth-bank-pin write-map 'rise-count-seen (+ 1 k) outs)
              (fq468-auth-bank-pin write-map 'count-seen k outs))
       (equal (fq468-auth-bank-pin write-map 'rise-word-seen (+ 1 k) outs)
              (fq468-auth-bank-pin write-map 'word-seen k outs))))

(defmacro fq468-prove-bank-model-write (bank)
  (let* ((suffix (str::natstr bank))
         (route (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (route-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (state-map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-STATE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (state-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-STATE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (port (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-DDR-TO-BANK-PORT-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (port-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-DDR-TO-BANK-PORT-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (write-map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (write-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (counter-step (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-DDR-AND-BANK-AGREE-AFTER-A-FILL-CLOCK-" suffix) 'fq468))
         (counter-history (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ALLOCATED-BANK-FOLLOWS-THE-DDR-RECEIVE-COUNTER-" suffix) 'fq468))
         (model-port (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ORDERED-DDR-RETURN-WRITES-THE-PAGE-IMAGE-WORD-TO-BANK-PORT-" suffix) 'fq468))
         (write-step (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-WRITE-CLOCK-INSTALLS-THE-PORT-WORD-" suffix) 'fq468))
         (bridge (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-DDR-FILL-SELECTS-THE-PHYSICAL-WRITE-SLOT-" suffix) 'fq468))
         (proof (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ORDERED-DDR-RETURN-INSTALLS-THE-ADDRESSED-IMAGE-WORD-IN-BANK-" suffix) 'fq468))
         (end '(fq468-after-clocks n (+ 2 k)))
         (outs '(fq468-outputs envs initst)))
    `(progn
       (local (defthm ,bridge
         (let* ((outs (fq468-outputs envs initst))
                (page (fq468-ddr-fill-pin 'page-seen k outs))
                (rank (fq468-ddr-fill-pin 'received-seen k outs))
                (write-map (,write-map)))
           (implies (and (fq468-bank-ddr-fill-clock ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) k envs outs)
                         (fq468-bank-ddr-counters-agree (,state-map) k outs)
                         (equal (fq468-ddr-fill-pin 'receive-seen k outs) 1)
                         (fq468-clock (,write-constraints) k envs outs)
                         (fq468-bank-write-samples-agree write-map k outs))
                    (and (fq468-ddr-fill-clock k envs outs)
                         (equal (loghead 2 page) ,bank)
                         (equal (fq468-auth-bank-pin (,port) 'bank-phase-seen k outs) 1)
                         (equal (fq468-auth-bank-pin (,port) 'bank-fault-seen k outs) 0)
                         (equal (fq468-ddr-transfer-pin 'valid-seen k outs) 1)
                         (equal (fq468-ddr-transfer-pin 'error-seen k outs) 0)
                         (unsigned-byte-p 7 rank)
                         (<= (fq468-ddr-fill-pin 'size-seen k outs) 128)
                         (equal (fq468-auth-bank-pin write-map 'word-seen k outs)
                                (fq468-auth-bank-pin (,port) 'write-word k outs))
                         (implies (unsigned-byte-p 256 (fq468-auth-bank-pin (,port) 'write-word k outs))
                                  (fq468-bank-cell-write-clock write-map (,write-constraints) rank k envs outs)))))
         :hints (("Goal"
                  :use ,counter-step
                  :in-theory (e/d (fq468-bank-ddr-fill-clock fq468-bank-ddr-counters-agree fq468-bank-fill-sample
                                   fq468-ddr-fill-clock fq468-auth-bank-pin fq468-ddr-fill-pin
                                   fq468-bank-cell-write-clock fq468-bank-write-samples-agree
                                   ,route ,state-map ,port ,write-map fq468-auth-ddr-fill-control-fsm-output-map
                                   unsigned-byte-p)
                                  (fq468-outputs lhs-eval-zx nth nthcdr take fq468-bank-route-sample fq468-clock
                                   fsm-eval g50-candidate-board-fsm lhprobe-constraintlist-overridemux-eval
                                   svex-envlists-ovtestsimilar loghead logtail floor oddp))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,proof
         (let* ((outs (fq468-outputs envs initst))
                (start (+ 2 k))
                (end (fq468-after-clocks n start))
                (page (fq468-ddr-fill-pin 'page-seen end outs))
                (rank (fq468-ddr-fill-pin 'received-seen end outs))
                (size (fq468-ddr-fill-pin 'size-seen end outs))
                (model-word (nth (+ (* 128 page) rank) image))
                (write-map (,write-map)))
           (implies (and (fq468-bank-ddr-allocation-clock ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) k envs outs)
                         (fq468-bank-ddr-fill-window n ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) start envs outs)
                         (fq468-bank-ddr-fill-clock ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) end envs outs)
                         (equal (fq468-ddr-fill-pin 'receive-seen end outs) 1)
                         (fq468-ddr-model-return n start end outs image)
                         (fq468-clock (,port-constraints) end envs outs)
                         (fq468-clock (,write-constraints) end envs outs)
                         (fq468-bank-write-samples-agree write-map end outs))
                    (and (equal (fq468-auth-bank-cell rank (fq468-auth-bank-pin write-map 'page-seen (+ 2 end) outs)) model-word)
                         (unsigned-byte-p 256 model-word) (unsigned-byte-p 7 rank) (<= size 128)
                         (fq468-bank-ddr-counters-agree (,state-map) (+ 2 end) outs)
                         (equal (fq468-ddr-fill-pin 'page-seen (+ 2 end) outs) page)
                         (equal (fq468-ddr-fill-pin 'size-seen (+ 2 end) outs) size)
                         (equal (fq468-ddr-fill-pin 'received-seen (+ 2 end) outs) (+ 1 rank))
                         (<= (+ 1 rank) size))))
         :hints (("Goal"
                  :use (,counter-history ,model-port fq468-g50-ordered-ddr-return-carries-its-page-image-word
                        (:instance fq468-bank-ddr-fill-window-qualifies-the-parent-clock-history
                          (bank ,bank) (route (,route)) (route-constraints (,route-constraints))
                          (state-map (,state-map)) (state-constraints (,state-constraints)) (k (+ 2 k)) (outs ,outs))
                        (:instance ,counter-step (k ,end))
                        (:instance ,bridge (k ,end))
                        (:instance ,write-step (k ,end) (row (fq468-ddr-fill-pin 'received-seen ,end ,outs))))
                  :in-theory (e/d (fq468-bank-ddr-allocation-clock fq468-bank-ddr-fill-clock)
                                  (fq468-outputs fq468-after-clocks fq468-bank-ddr-fill-window fq468-bank-ddr-counters-agree
                                   fq468-bank-fill-sample fq468-bank-allocation-sample fq468-ddr-allocation-clock
                                   fq468-ddr-fill-window fq468-ddr-fill-clock fq468-ddr-fill-pin fq468-ddr-return-word
                                   fq468-ddr-model-return fq468-auth-bank-pin fq468-clock fq468-bank-write-samples-agree
                                   fq468-bank-cell-write-clock fq468-auth-bank-cell unsigned-byte-p loghead nth))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-bank-model-write 0)
(fq468-prove-bank-model-write 1)
(fq468-prove-bank-model-write 2)
(fq468-prove-bank-model-write 3)
