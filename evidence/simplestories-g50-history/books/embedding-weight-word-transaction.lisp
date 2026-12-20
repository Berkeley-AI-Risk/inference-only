(in-package "SV")

(include-book "embedding-auth-owned-weight" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-reader-request-service" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-weight-accounting" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-width-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-weight-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(local (in-theory (enable (:executable-counterpart fq468-weight-accounting-fsm-output-map)
                          (:executable-counterpart fq468-weight-accounting-spec)
                          (:executable-counterpart fq468-embedding-width-adapter-fsm-output-map)
                          (:executable-counterpart fq468-embedding-width-adapter-spec))))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-weight-word-return-only-algebra
    :svtv fq468-embedding-weight-route :svtv-spec fq468-embedding-weight-route-spec
    :input-vars () :spec-override-vars () :override-vars (response adapter-ready)
    :override-var-bindings ((phase 4) (owner 2) (fail 0) (meta-fail 0) (upstream 0) (clear 0) (error 0))
    :unsigned-byte-hyps t :output-vars (response-ready response-take adapter-take)
    :concl (let ((take (if (and (equal response 1) (equal adapter-ready 1)) 1 0)))
             (and (equal response-ready adapter-ready)
                  (equal response-take take) (equal adapter-take take)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-live-weight-return-takes-the-width-adapter-input
    :svtv-spec-thmname fq468-weight-word-return-only-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-weight-word-route-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-embedding-weight-route-fsm-output-map))) (nth k outs)))

(defund fq468-weight-word-input-clock (k envs outs)
  (and (fq468-clock (fq468-embedding-weight-route-fsm-constraints) k envs outs)
       (equal (fq468-weight-word-route-pin 'phase-seen k outs) 4)
       (equal (fq468-weight-word-route-pin 'owner-seen k outs) 2)
       (equal (fq468-weight-word-route-pin 'fail-seen k outs) 0)
       (equal (fq468-weight-word-route-pin 'meta-fail-seen k outs) 0)
       (equal (fq468-weight-word-route-pin 'upstream-seen k outs) 0)
       (equal (fq468-weight-word-route-pin 'clear-seen k outs) 0)
       (unsigned-byte-p 1 (fq468-weight-word-route-pin 'adapter-ready-seen k outs))))

(local (defthm fq468-weight-word-first-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-weight-word-transaction-observers-agree
  (let ((memory (fq468-embedding-memory-edge-fsm-output-map))
        (adapter (fq468-embedding-width-adapter-fsm-output-map))
        (route (fq468-embedding-weight-route-fsm-output-map))
        (group (fq468-weight-accounting-fsm-output-map)))
    (and (equal (cadr (hons-get 'address group)) (cadr (hons-get 'req-address-seen memory)))
         (equal (cadr (hons-get 'reader-rsp-valid memory)) (cadr (hons-get 'response-seen route)))
         (equal (cadr (hons-get 'reader-fault memory)) (cadr (hons-get 'error-seen route)))
         (equal (cadr (hons-get 'rsp-ready-seen memory)) (cadr (hons-get 'response-ready route)))
         (equal (cadr (hons-get 'receive-seen group)) (cadr (hons-get 'response-take route)))
         (equal (cadr (hons-get 'take-word-seen adapter)) (cadr (hons-get 'adapter-take route)))))
  :hints (("Goal"
           :in-theory (enable fq468-embedding-memory-edge-fsm-output-map
                              fq468-embedding-width-adapter-fsm-output-map
                              fq468-embedding-weight-route-fsm-output-map
                              fq468-weight-accounting-fsm-output-map)))
  :rule-classes nil))

(defthm fq468-g50-error-free-owned-weight-reply-enters-the-width-adapter
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-weight-word-input-clock k envs outs)
                  (equal (fq468-embedding-memory-pin 'reader-rsp-valid k outs) 1)
                  (equal (fq468-embedding-memory-pin 'rsp-ready-seen k outs) 1)
                  (equal (fq468-embedding-memory-pin 'reader-fault k outs) 0))
             (and (fq468-width-input-transfer-p k outs)
                  (equal (fq468-weight-accounting-pin 'receive-seen k outs) 1)
                  (equal (fq468-width-pin 'word-seen k outs)
                         (fq468-embedding-memory-pin 'reader-data k outs)))))
  :hints (("Goal"
           :use (fq468-weight-word-transaction-observers-agree
                 fq468-g50-embedding-weight-payload-probes-share-the-physical-data-path
                 (:instance fq468-g50-live-weight-return-takes-the-width-adapter-input (base-cycle k))
                 fq468-weight-word-first-sample-has-no-overrides)
           :in-theory (e/d (fq468-weight-word-input-clock fq468-weight-word-route-pin
                            fq468-width-input-transfer-p fq468-weight-accounting-pin fq468-width-pin
                            fq468-embedding-memory-pin fq468-outputs fq468-clock
                            fq468-weight-accounting-fsm-output-map fq468-embedding-memory-edge-fsm-output-map
                            fq468-embedding-width-adapter-fsm-output-map fq468-embedding-weight-route-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-weight-shell-transaction (request-clocks owner-clocks fifo-clocks k envs outs)
  (let* ((admission (fq468-after-clocks request-clocks (+ 2 k)))
         (retire (fq468-after-clocks owner-clocks (+ 2 admission)))
         (accept (fq468-after-clocks fifo-clocks (+ 2 retire))))
    (and (fq468-embedding-reader-request-clock k envs outs)
         (fq468-q2-admitted-record-retires :request request-clocks k envs outs)
         (fq468-shell-service-request-clock admission envs outs)
         (fq468-owner-request-reaches-response-head owner-clocks admission envs outs)
         (fq468-shell-service-response-clock retire envs outs)
         (fq468-q2-admitted-record-retires :response fifo-clocks retire envs outs)
         (fq468-embedding-reader-reply-clock accept envs outs)
         (fq468-weight-word-input-clock accept envs outs))))

(defmacro fq468-prove-weight-word-transaction (bank)
  (let* ((suffix (str::natstr bank))
         (service (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-SERVICE-EDGE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (service-spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-SERVICE-SPEC-" suffix) 'fq468))
         (service-window (intern-in-package-of-symbol (concatenate 'string "FQ468-OWNED-WEIGHT-SERVICE-WINDOW-" suffix) 'fq468))
         (bank-window (intern-in-package-of-symbol (concatenate 'string "FQ468-WEIGHT-BANK-READ-AND-REPLY-WINDOW-" suffix) 'fq468))
         (fault-alias (intern-in-package-of-symbol (concatenate 'string "FQ468-WEIGHT-WORD-SERVICE-OBSERVERS-AGREE-" suffix) 'fq468))
         (fault-pin (intern-in-package-of-symbol (concatenate 'string "FQ468-WEIGHT-WORD-SERVICE-RETIREMENT-IS-FAULT-FREE-" suffix) 'fq468))
         (source (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ADMITTED-WEIGHT-REQUEST-RETURNS-ITS-OWN-MODEL-WORD-" suffix) 'fq468))
         (word (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-TRACKED-GROUP-REQUEST-SUPPLIES-ITS-AUTHENTICATED-ADAPTER-WORD-" suffix) 'fq468))
         (admit '(fq468-after-clocks request-clocks (+ 2 k)))
         (retire `(fq468-after-clocks owner-clocks (+ 2 ,admit)))
         (accept `(fq468-after-clocks fifo-clocks (+ 2 ,retire)))
         (outs '(fq468-outputs envs initst)))
    `(progn
       (local (in-theory (enable (:executable-counterpart ,service)
                                 (:executable-counterpart ,service-spec))))
       (local (defthm ,fault-alias
         (let ((bank (,service)) (auth (fq468-auth-service-edge-fsm-output-map)))
           (and (equal (cadr (hons-get 'fault-seen bank)) (cadr (hons-get 'fault-seen auth)))
                (equal (cadr (hons-get 'delivered-word bank)) (cadr (hons-get 'response-data auth)))))
         :hints (("Goal" :in-theory (enable ,service fq468-auth-service-edge-fsm-output-map)))
         :rule-classes nil))
       (local (defthm ,fault-pin
         (let* ((outs (fq468-outputs envs initst))
                (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission)))
                (retire (fq468-after-clocks stalls (+ 2 dispatch))))
           (implies (and (,service-window dispatch-clocks stalls before-return tail-clocks post-clocks
                                         admission allocation envs outs image)
                         (fq468-shell-service-response-clock retire envs outs)
                         (fq468-clock (fq468-auth-service-edge-fsm-constraints) retire envs outs))
                    (and (equal (fq468-model-service-pin 'response-fault retire outs) 0)
                         (equal (fq468-model-service-pin 'response-data retire outs)
                                (fq468-auth-bank-pin (,service) 'delivered-word retire outs)))))
         :hints (("Goal"
                  :use (,fault-alias
                        (:instance fq468-g50-auth-service-fault-reaches-the-model-response
                          (base-cycle (fq468-after-clocks stalls (+ 2 (fq468-after-clocks dispatch-clocks (+ 2 admission))))))
                        (:instance fq468-weight-word-first-sample-has-no-overrides
                          (k (fq468-after-clocks stalls (+ 2 (fq468-after-clocks dispatch-clocks (+ 2 admission)))))))
                  :in-theory (e/d (,service-window ,bank-window fq468-bank-response-service-ready
                                   fq468-auth-service-takes-bank-reply fq468-model-service-pin
                                   fq468-auth-bank-pin ,service fq468-auth-service-edge-fsm-output-map
                                   fq468-clock fq468-outputs)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   fq468-shell-service-response-clock fq468-after-clocks))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,word
         (let* ((outs ,outs)
                (admission ,admit)
                (retire ,retire)
                (accept ,accept)
                (address (+ base (fq468-weight-accounting-pin 'issued-seen k outs))))
           (implies (and (fq468-weight-accounting-state base k outs)
                         (fq468-weight-accounting-clock k envs outs)
                         (equal (fq468-weight-accounting-pin 'issue-seen k outs) 1)
                         (fq468-weight-shell-transaction request-clocks owner-clocks fifo-clocks k envs outs)
                         (,service-window dispatch-clocks stalls before-return tail-clocks post-clocks
                                          admission allocation envs outs image)
                         (equal (fq468-after-clocks stalls
                                                   (+ 2 (fq468-after-clocks dispatch-clocks (+ 2 admission))))
                                retire)
                         (fq468-clock (fq468-auth-service-edge-fsm-constraints) retire envs outs))
                    (and (fq468-width-input-transfer-p accept outs)
                         (equal (fq468-weight-accounting-pin 'receive-seen accept outs) 1)
                         (unsigned-byte-p 256 (nth address image))
                         (equal (fq468-width-pin 'word-seen accept outs) (nth address image)))))
         :hints (("Goal"
                  :use (fq468-g50-weight-accounting-preserves-the-group-and-advances-the-counters
                        fq468-weight-word-transaction-observers-agree
                        (:instance fq468-g50-tracked-embedding-request-reaches-the-model-service-with-its-address
                          (n request-clocks))
                        (:instance ,source (admission ,admit))
                        (:instance ,fault-pin (admission ,admit))
                        (:instance fq468-g50-model-service-reply-reaches-the-embedding-reader-through-the-shell
                          (k ,admit))
                        (:instance fq468-g50-error-free-owned-weight-reply-enters-the-width-adapter
                          (k ,accept)))
                  :in-theory (e/d (fq468-weight-shell-transaction fq468-weight-accounting-pin fq468-embedding-memory-pin
                                   fq468-weight-accounting-fsm-output-map fq468-embedding-memory-edge-fsm-output-map)
                                  (fq468-outputs fq468-after-clocks fq468-weight-accounting-state fq468-weight-accounting-clock
                                   fq468-embedding-reader-request-clock fq468-q2-admitted-record-retires
                                   fq468-shell-service-request-clock fq468-shell-service-response-clock
                                   fq468-owner-request-reaches-response-head fq468-embedding-reader-reply-clock
                                   fq468-weight-word-input-clock fq468-model-service-pin fq468-auth-bank-pin
                                   fq468-auth-request-write-pin fq468-width-input-transfer-p fq468-width-pin
                                   ,service-window lhs-eval-zx nth unsigned-byte-p))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-weight-word-transaction 0)
(fq468-prove-weight-word-transaction 1)
(fq468-prove-weight-word-transaction 2)
(fq468-prove-weight-word-transaction 3)
