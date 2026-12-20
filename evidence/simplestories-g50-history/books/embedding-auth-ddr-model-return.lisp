(in-package "SV")

(include-book "embedding-auth-ddr-receive-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-ddr-to-bank-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-capture"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

; All four routing views observe the same physical raw response data input.
(defund fq468-ddr-return-word (k outs)
  (fq468-auth-bank-pin (fq468-auth-ddr-to-bank-port-0-fsm-output-map) 'word-seen k outs))

; The ordered endpoint associates a return with an earlier accepted address.
; This is a contract on the external storage supplying the guarded board.
(defund fq468-ddr-model-return (n start end outs image)
  (let* ((rank (fq468-ddr-fill-pin 'received-seen end outs))
         (address (nth rank (fq468-ddr-accepted-addresses n start outs)))
         (word (fq468-ddr-return-word end outs)))
    (and (natp address) (< address (len image))
         (unsigned-byte-p 256 word)
         (equal word (nth address image)))))

(defthm fq468-g50-ordered-ddr-return-carries-its-page-image-word
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (end (fq468-after-clocks n start))
         (page (fq468-ddr-fill-pin 'page-seen end outs))
         (rank (fq468-ddr-fill-pin 'received-seen end outs))
         (word (fq468-ddr-return-word end outs)))
    (implies (and (fq468-ddr-allocation-clock k envs outs)
                  (fq468-ddr-fill-window n start envs outs)
                  (fq468-ddr-fill-clock end envs outs)
                  (equal (fq468-ddr-fill-pin 'receive-seen end outs) 1)
                  (fq468-ddr-model-return n start end outs image))
             (and (unsigned-byte-p 256 word)
                  (equal word (nth (+ (* 128 page) rank) image)))))
  :hints (("Goal"
           :use fq468-g50-ddr-receive-counter-selects-the-issued-address-in-this-fill
           :in-theory (e/d (fq468-ddr-model-return)
                           (fq468-outputs fq468-after-clocks fq468-ddr-allocation-clock fq468-ddr-fill-window
                            fq468-ddr-fill-clock fq468-ddr-fill-pin fq468-ddr-accepted-addresses fq468-ddr-return-word
                            unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-ddr-live-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(defmacro fq468-prove-model-ddr-return-to-bank (bank)
  (let* ((suffix (str::natstr bank))
         (map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-DDR-TO-BANK-PORT-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-DDR-TO-BANK-PORT-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (route (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-DDR-RETURN-DRIVES-THE-PAGE-BANK-WRITE-PORT-" suffix) 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string "FQ468-QUALIFIED-RETURN-DRIVES-THE-BANK-PORT-" suffix) 'fq468))
         (proof (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ORDERED-DDR-RETURN-WRITES-THE-PAGE-IMAGE-WORD-TO-BANK-PORT-" suffix) 'fq468)))
    `(progn
       (local (defthm ,edge
         (let* ((outs (fq468-outputs envs initst))
                (page (fq468-ddr-fill-pin 'page-seen k outs))
                (map (,map)))
           (implies (and (fq468-ddr-fill-clock k envs outs)
                         (fq468-clock (,constraints) k envs outs)
                         (equal (loghead 2 page) ,bank)
                         (< (fq468-ddr-fill-pin 'received-seen k outs) (fq468-ddr-fill-pin 'issued-seen k outs))
                         (equal (fq468-ddr-transfer-pin 'valid-seen k outs) 1)
                         (equal (fq468-ddr-transfer-pin 'error-seen k outs) 0)
                         (equal (fq468-auth-bank-pin map 'bank-phase-seen k outs) 1)
                         (equal (fq468-auth-bank-pin map 'bank-fault-seen k outs) 0)
                         (unsigned-byte-p 256 (fq468-ddr-return-word k outs)))
                    (and (equal (fq468-auth-bank-pin map 'write-enable k outs) 1)
                         (equal (fq468-auth-bank-pin map 'write-word k outs) (fq468-ddr-return-word k outs)))))
         :hints (("Goal"
                  :use ((:instance ,route (base-cycle k))
                        (:instance fq468-ddr-live-sample-has-no-overrides (samples (nthcdr k envs))))
                  :in-theory (e/d (fq468-clock fq468-outputs fq468-ddr-fill-clock fq468-ddr-fill-pin
                                   fq468-ddr-transfer-pin fq468-auth-bank-pin fq468-ddr-return-word ,map
                                   fq468-auth-ddr-to-bank-port-0-fsm-output-map
                                   fq468-auth-ddr-fill-control-fsm-output-map fq468-auth-ddr-edge-fsm-output-map)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   unsigned-byte-p loghead))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,proof
         (let* ((outs (fq468-outputs envs initst))
                (start (+ 2 k))
                (end (fq468-after-clocks n start))
                (map (,map))
                (page (fq468-ddr-fill-pin 'page-seen end outs))
                (rank (fq468-ddr-fill-pin 'received-seen end outs)))
           (implies (and (fq468-ddr-allocation-clock k envs outs)
                         (fq468-ddr-fill-window n start envs outs)
                         (fq468-ddr-fill-clock end envs outs)
                         (equal (fq468-ddr-fill-pin 'receive-seen end outs) 1)
                         (fq468-ddr-model-return n start end outs image)
                         (fq468-clock (,constraints) end envs outs)
                         (equal (loghead 2 page) ,bank)
                         (equal (fq468-ddr-transfer-pin 'valid-seen end outs) 1)
                         (equal (fq468-ddr-transfer-pin 'error-seen end outs) 0)
                         (equal (fq468-auth-bank-pin map 'bank-phase-seen end outs) 1)
                         (equal (fq468-auth-bank-pin map 'bank-fault-seen end outs) 0))
                    (and (equal (fq468-auth-bank-pin map 'write-enable end outs) 1)
                         (equal (fq468-auth-bank-pin map 'write-word end outs)
                                (nth (+ (* 128 page) rank) image)))))
         :hints (("Goal"
                  :use (fq468-g50-ddr-receive-counter-selects-the-issued-address-in-this-fill
                        fq468-g50-ordered-ddr-return-carries-its-page-image-word
                        (:instance ,edge (k (fq468-after-clocks n (+ 2 k)))))
                  :in-theory (disable fq468-outputs fq468-after-clocks fq468-ddr-allocation-clock fq468-ddr-fill-window
                                      fq468-ddr-fill-clock fq468-ddr-fill-pin fq468-ddr-transfer-pin fq468-ddr-return-word
                                      fq468-ddr-model-return fq468-auth-bank-pin fq468-clock unsigned-byte-p loghead nth)
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-model-ddr-return-to-bank 0)
(fq468-prove-model-ddr-return-to-bank 1)
(fq468-prove-model-ddr-return-to-bank 2)
(fq468-prove-model-ddr-return-to-bank 3)
