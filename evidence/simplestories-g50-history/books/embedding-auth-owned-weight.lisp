(in-package "SV")

(include-book "embedding-auth-weight-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-model-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-delivery"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-owned-metadata"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-bank-response-service-ready (service constraints k envs outs)
  (fq468-auth-service-takes-bank-reply (fq468-auth-bank-pin service 'source-seen k outs) service constraints k envs outs))

(defmacro fq468-prove-owned-weight-response (bank)
  (let* ((suffix (str::natstr bank))
         (dispatch-map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-WEIGHT-DISPATCH-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (dispatch-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-WEIGHT-DISPATCH-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (post (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-POST-FILL-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (reply (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-REPLY-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (reply-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-REPLY-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (storage (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-STORAGE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (storage-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-STORAGE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (service (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-SERVICE-EDGE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (service-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-SERVICE-EDGE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (calendar (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-MODEL-READ-CALENDAR-" suffix) 'fq468))
         (dispatch (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ADMITTED-WEIGHT-ADDRESS-REACHES-ITS-BANK-READ-" suffix) 'fq468))
         (model-read (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-VERIFIED-BANK-READ-CAPTURES-THE-LOADED-IMAGE-WORD-" suffix) 'fq468))
         (deliver (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-READ-DELIVERS-ITS-ADDRESSED-WORD-" suffix) 'fq468))
         (aliases (intern-in-package-of-symbol (concatenate 'string "FQ468-WEIGHT-DISPATCH-AND-RESPONSE-OBSERVE-THE-BANK-AND-SOURCE-" suffix) 'fq468))
         (bank-window (intern-in-package-of-symbol (concatenate 'string "FQ468-WEIGHT-BANK-READ-AND-REPLY-WINDOW-" suffix) 'fq468))
         (window (intern-in-package-of-symbol (concatenate 'string "FQ468-OWNED-WEIGHT-SERVICE-WINDOW-" suffix) 'fq468))
         (proof (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ADMITTED-WEIGHT-REQUEST-RETURNS-ITS-OWN-MODEL-WORD-" suffix) 'fq468))
         (outs '(fq468-outputs envs initst))
         (dispatch-time '(fq468-after-clocks dispatch-clocks (+ 2 admission)))
         (retire-time `(fq468-after-clocks stalls (+ 2 ,dispatch-time))))
    `(progn
       (local (defthm ,aliases
         (and (equal (fq468-auth-bank-pin (,dispatch-map) 'page-seen k outs)
                     (fq468-auth-bank-pin (,post) 'page-seen k outs))
              (equal (fq468-auth-bank-pin (,service) 'source-seen k outs)
                     (fq468-auth-response-pin 'source k outs)))
         :hints (("Goal" :in-theory (enable fq468-auth-bank-pin fq468-auth-response-pin ,dispatch-map ,post ,service
                                            fq468-auth-response-source-edge-fsm-output-map)))
         :rule-classes nil))
       (defund ,bank-window (dispatch-clocks stalls before-return tail-clocks post-clocks
                             admission allocation envs outs image)
         (let* ((address (fq468-auth-request-write-pin 'address-seen admission outs))
                (return-edge (fq468-after-clocks before-return (+ 2 allocation)))
                (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission)))
                (retire (fq468-after-clocks stalls (+ 2 dispatch))))
           (and (fq468-weight-service-address-p address)
                 (equal (loghead 2 (logtail 7 address)) ,bank)
                 (fq468-weight-dispatch-sample (,dispatch-map) (,dispatch-constraints) dispatch envs outs)
                 (,calendar before-return tail-clocks post-clocks allocation envs outs image)
                 (equal (fq468-bank-model-read-time before-return tail-clocks post-clocks allocation) dispatch)
                 (equal (fq468-ddr-fill-pin 'received-seen return-edge outs) (loghead 7 address))
                 (fq468-clock (,reply-constraints) dispatch envs outs)
                 (fq468-auth-bank-reply-clock (,reply) dispatch envs outs)
                 (fq468-auth-bank-stall-window stalls (,reply) (,storage) (,reply-constraints) (,storage-constraints)
                                              (+ 2 dispatch) envs outs)
                 (fq468-bank-response-service-ready (,service) (,service-constraints) retire envs outs))))
       (defund ,window (dispatch-clocks stalls before-return tail-clocks post-clocks
                        admission allocation envs outs image)
         (let ((dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission))))
           (and (,bank-window dispatch-clocks stalls before-return tail-clocks post-clocks
                              admission allocation envs outs image)
                (fq468-auth-admission-to-dispatch-window dispatch-clocks admission envs outs)
                (fq468-auth-dispatch-to-response-head-window stalls dispatch envs outs))))
       (defthm ,proof
         (let* ((outs (fq468-outputs envs initst))
                (address (fq468-auth-request-write-pin 'address-seen admission outs))
                (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission)))
                (retire (fq468-after-clocks stalls (+ 2 dispatch))))
           (implies (,window dispatch-clocks stalls before-return tail-clocks post-clocks
                             admission allocation envs outs image)
                    (and (equal (fq468-auth-bank-pin (,service) 'transfer retire outs) 1)
                         (unsigned-byte-p 256 (nth address image))
                         (equal (fq468-auth-bank-pin (,service) 'delivered-word retire outs) (nth address image)))))
         :hints (("Goal"
                  :use ((:instance ,dispatch (n dispatch-clocks) (k admission))
                        (:instance ,model-read (k allocation))
                        (:instance ,aliases (k ,dispatch-time) (outs ,outs))
                        (:instance ,aliases (k ,retire-time) (outs ,outs))
                        (:instance fq468-g50-tracked-response-head-uses-the-dispatch-bank-and-metadata-flag
                          (n stalls) (k ,dispatch-time))
                        (:instance ,deliver (n stalls) (k ,dispatch-time)))
                  :in-theory (e/d (,window ,bank-window ,calendar fq468-bank-response-service-ready fq468-auth-service-takes-bank-reply logapp)
                                  (fq468-outputs fq468-after-clocks fq468-auth-request-write-pin fq468-ddr-fill-pin
                                   fq468-auth-admission-to-dispatch-window fq468-weight-service-address-p fq468-weight-dispatch-sample
                                   fq468-bank-model-read-time fq468-auth-dispatch-to-response-head-window fq468-auth-response-pin
                                   fq468-bank-ddr-allocation-clock fq468-bank-ddr-fill-window fq468-bank-ddr-fill-clock
                                   fq468-ddr-model-return fq468-bank-write-samples-agree fq468-bank-loaded-fill-window
                                   fq468-bank-post-fill-window fq468-auth-bank-readable-word fq468-auth-bank-reply-clock
                                   fq468-auth-bank-stall-window fq468-auth-bank-cell fq468-clock fq468-auth-bank-pin
                                   unsigned-byte-p loghead logtail nth))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-owned-weight-response 0)
(fq468-prove-owned-weight-response 1)
(fq468-prove-owned-weight-response 2)
(fq468-prove-owned-weight-response 3)
