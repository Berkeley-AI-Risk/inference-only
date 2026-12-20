(in-package "SV")

(include-book "embedding-weight-return-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(local (defthm fq468-projection-auth-bank-low-sample-uses-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(defmacro fq468-prove-authenticated-layer-word-from-bank (bank)
  (let* ((index (str::natstr bank))
         (map (intern-in-package-of-symbol
               (concatenate 'string "FQ468-AUTH-BANK-SERVICE-EDGE-" index "-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol
                       (concatenate 'string "FQ468-AUTH-BANK-SERVICE-EDGE-" index "-FSM-CONSTRAINTS") 'fq468))
         (spec (intern-in-package-of-symbol
                (concatenate 'string "FQ468-AUTH-BANK-SERVICE-SPEC-" index) 'fq468))
         (aliases (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-LAYER-BANK-SERVICE-ALIASES-" index) 'fq468))
         (window (intern-in-package-of-symbol
                  (concatenate 'string "FQ468-OWNED-WEIGHT-SERVICE-WINDOW-" index) 'fq468))
         (bank-window (intern-in-package-of-symbol
                       (concatenate 'string "FQ468-WEIGHT-BANK-READ-AND-REPLY-WINDOW-" index) 'fq468))
         (prior (intern-in-package-of-symbol
                 (concatenate 'string "FQ468-G50-ADMITTED-WEIGHT-REQUEST-RETURNS-ITS-OWN-MODEL-WORD-" index) 'fq468))
         (result (intern-in-package-of-symbol
                  (concatenate 'string "FQ468-G50-AUTHENTICATED-MODEL-RESPONSE-AT-BANK-" index) 'fq468))
         (retire '(fq468-after-clocks stalls (+ 2 (fq468-after-clocks dispatch-clocks (+ 2 admission))))))
    `(progn
       (local (defthm ,aliases
         (let ((service (,map))
               (shared (fq468-auth-service-edge-fsm-output-map))
               (queue (fq468-auth-queue-control-fsm-output-map)))
           (and (equal (,constraints) (fq468-auth-service-edge-fsm-constraints))
                (equal (cadr (hons-get 'fault-seen service)) (cadr (hons-get 'fault-seen shared)))
                (equal (cadr (hons-get 'valid service)) (cadr (hons-get 'response shared)))
                (equal (cadr (hons-get 'delivered-word service)) (cadr (hons-get 'response-data shared)))
                (equal (cadr (hons-get 'transfer service)) (cadr (hons-get 'retire-seen queue)))))
         :hints (("Goal" :in-theory (enable ,map ,constraints (:e ,spec) fq468-auth-service-edge-fsm-constraints
                                            fq468-auth-service-edge-fsm-output-map
                                            fq468-auth-queue-control-fsm-output-map)))
         :rule-classes nil))
       (local (defthm ,result
         (let* ((outs (fq468-outputs envs initst))
                (retire ,retire)
                (word (nth (fq468-auth-request-write-pin 'address-seen admission outs) image)))
           (implies (,window dispatch-clocks stalls before-return tail-clocks post-clocks
                             admission allocation envs outs image)
                    (and (equal (fq468-auth-queue-control-pin 'admit-seen admission outs) 1)
                         (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                         (equal (fq468-model-service-pin 'response-fault retire outs) 0)
                         (unsigned-byte-p 256 word)
                         (equal (fq468-model-service-pin 'response-data retire outs) word))))
         :hints (("Goal"
                  :use (,prior ,aliases
                        (:instance fq468-projection-auth-bank-low-sample-uses-no-overrides
                          (samples (nthcdr ,retire envs)))
                        (:instance fq468-g50-auth-service-fault-reaches-the-model-response (base-cycle ,retire)))
                  :in-theory (e/d (,window ,bank-window fq468-bank-response-service-ready
                                   fq468-auth-service-takes-bank-reply fq468-clock fq468-outputs
                                   fq468-auth-admission-to-dispatch-window
                                   fq468-auth-bank-pin fq468-model-service-pin fq468-auth-queue-control-pin)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   fq468-after-clocks fq468-auth-request-write-pin
                                   fq468-auth-dispatch-to-response-head-window fq468-auth-request-history-clock
                                   fq468-auth-request-head-agrees fq468-auth-request-survives fq468-auth-request-rank-after
                                   unsigned-byte-p loghead logtail svex-envlists-ovtestsimilar
                                   lhprobe-constraintlist-overridemux-eval))
                  :do-not-induct t))
         :rule-classes nil)))))

(fq468-prove-authenticated-layer-word-from-bank 0)
(fq468-prove-authenticated-layer-word-from-bank 1)
(fq468-prove-authenticated-layer-word-from-bank 2)
(fq468-prove-authenticated-layer-word-from-bank 3)

(defthm fq468-g50-authenticated-weight-service-returns-the-addressed-model-word
  (let* ((outs (fq468-outputs envs initst))
         (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission)))
         (retire (fq468-after-clocks stalls (+ 2 dispatch)))
         (word (nth (fq468-auth-request-write-pin 'address-seen admission outs) image)))
    (implies (fq468-weight-bank-service-window bank dispatch-clocks stalls before-return tail-clocks post-clocks
                                              admission allocation envs outs image)
             (and (equal (fq468-auth-queue-control-pin 'admit-seen admission outs) 1)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                  (equal (fq468-model-service-pin 'response-fault retire outs) 0)
                  (unsigned-byte-p 256 word)
                  (equal (fq468-model-service-pin 'response-data retire outs) word))))
  :hints (("Goal"
           :use (fq468-g50-authenticated-model-response-at-bank-0 fq468-g50-authenticated-model-response-at-bank-1
                 fq468-g50-authenticated-model-response-at-bank-2 fq468-g50-authenticated-model-response-at-bank-3)
           :in-theory (e/d (fq468-weight-bank-service-window)
                           (fq468-outputs fq468-after-clocks fq468-auth-request-write-pin fq468-auth-queue-control-pin
                            fq468-model-service-pin unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil)
