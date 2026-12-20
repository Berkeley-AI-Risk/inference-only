(in-package "SV")

(include-book "embedding-auth-bank-lifetime-control" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-fill-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-weight-return-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defmacro fq468-define-complete-weight-bank-epoch (bank)
  (let* ((suffix (str::natstr bank))
         (main "FQ468-")
         (allocation-map (intern-in-package-of-symbol
                          (concatenate 'string main "AUTH-BANK-ALLOCATION-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (allocation-constraints (intern-in-package-of-symbol
                                  (concatenate 'string main "AUTH-BANK-ALLOCATION-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (route (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-FILL-ROUTE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (route-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-FILL-ROUTE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (state-map (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-FILL-STATE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (state-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-FILL-STATE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (write-map (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-WRITE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (write-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-WRITE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (port-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-DDR-TO-BANK-PORT-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (post (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-POST-FILL-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (post-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-POST-FILL-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (gate (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-READ-GATE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (gate-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-READ-GATE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (storage (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-STORAGE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (storage-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-STORAGE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (dispatch-map (intern-in-package-of-symbol (concatenate 'string main "AUTH-WEIGHT-DISPATCH-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (dispatch-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-WEIGHT-DISPATCH-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (reply (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-REPLY-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (reply-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-REPLY-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (service (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-SERVICE-EDGE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (service-constraints (intern-in-package-of-symbol (concatenate 'string main "AUTH-BANK-SERVICE-EDGE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (select (intern-in-package-of-symbol (concatenate 'string main "G50-READY-BANK-SELECTS-THE-ALLOCATION-OF-ITS-PAGE-" suffix) 'fq468))
         (calendar (intern-in-package-of-symbol (concatenate 'string main "BANK-MODEL-READ-CALENDAR-" suffix) 'fq468))
         (existing-window (intern-in-package-of-symbol (concatenate 'string main "WEIGHT-BANK-READ-AND-REPLY-WINDOW-" suffix) 'fq468))
         (boundary (intern-in-package-of-symbol (concatenate 'string main "WEIGHT-BANK-EPOCH-BOUNDARY-" suffix) 'fq468))
         (epoch (intern-in-package-of-symbol (concatenate 'string main "WEIGHT-COMPLETE-BANK-EPOCH-" suffix) 'fq468))
         (phase-agrees (intern-in-package-of-symbol (concatenate 'string main "WEIGHT-READ-AND-ALLOCATION-OBSERVE-THE-SAME-PHASE-" suffix) 'fq468))
         (read-ready (intern-in-package-of-symbol (concatenate 'string main "WEIGHT-READ-ENTERS-THE-ALLOCATION-READY-PHASE-" suffix) 'fq468))
         (proof (intern-in-package-of-symbol (concatenate 'string main "G50-COMPLETE-BANK-EPOCH-SUPPLIES-ITS-WEIGHT-WITNESS-" suffix) 'fq468))
         (fill-args `(,bank (,route) (,route-constraints) (,state-map) (,state-constraints)))
         (write-args `((,write-map) (,write-constraints)))
         (outs '(fq468-outputs envs initst))
         (dispatch '(fq468-after-clocks dispatch-clocks (+ 2 admission)))
         (alloc `(fq468-after-clocks
                  (fq468-bank-last-allocation-offset epoch-clocks (,allocation-map) epoch-start ,outs)
                  epoch-start))
         (row `(loghead 7 (fq468-auth-request-write-pin 'address-seen admission ,outs))))
    `(progn
       (defund ,boundary (dispatch-clocks stalls epoch-clocks epoch-start admission envs outs)
         (let* ((address (fq468-auth-request-write-pin 'address-seen admission outs))
                (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission)))
                (retire (fq468-after-clocks stalls (+ 2 dispatch)))
                (offset (fq468-bank-last-allocation-offset epoch-clocks (,allocation-map) epoch-start outs))
                (allocation (fq468-after-clocks offset epoch-start)))
           (and (equal (fq468-after-clocks epoch-clocks epoch-start) dispatch)
                (equal (fq468-auth-bank-pin (,allocation-map) 'phase-seen epoch-start outs) 0)
                (fq468-bank-qualified-allocation-window epoch-clocks (,allocation-map) (,allocation-constraints) epoch-start envs outs)
                (fq468-bank-ddr-allocation-clock ,@fill-args allocation envs outs)
                (fq468-clock (,storage-constraints) dispatch envs outs)
                (fq468-clock (,gate-constraints) dispatch envs outs)
                (fq468-auth-bank-readable-word (,gate) (,storage) dispatch outs)
                (fq468-weight-service-address-p address)
                (equal (loghead 2 (logtail 7 address)) ,bank)
                (fq468-weight-dispatch-sample (,dispatch-map) (,dispatch-constraints) dispatch envs outs)
                (fq468-clock (,reply-constraints) dispatch envs outs)
                (fq468-auth-bank-reply-clock (,reply) dispatch envs outs)
                (fq468-auth-bank-stall-window stalls (,reply) (,storage) (,reply-constraints) (,storage-constraints)
                                              (+ 2 dispatch) envs outs)
                (fq468-bank-response-service-ready (,service) (,service-constraints) retire envs outs))))
       (defund ,epoch (dispatch-clocks stalls epoch-clocks epoch-start fill-clocks post-clocks admission envs outs image)
         (let* ((address (fq468-auth-request-write-pin 'address-seen admission outs))
                (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission)))
                (offset (fq468-bank-last-allocation-offset epoch-clocks (,allocation-map) epoch-start outs))
                (allocation (fq468-after-clocks offset epoch-start))
                (start (+ 2 allocation))
                (sealed (fq468-after-clocks fill-clocks start)))
           (and (,boundary dispatch-clocks stalls epoch-clocks epoch-start admission envs outs)
                (natp fill-clocks)
                (fq468-bank-whole-fill-window fill-clocks ,@fill-args ,@write-args (,port-constraints) start envs outs)
                (fq468-ordered-ddr-image-window fill-clocks 0 start start outs image)
                (equal (fq468-ddr-fill-pin 'received-seen sealed outs) (fq468-ddr-fill-pin 'size-seen sealed outs))
                (< (loghead 7 address) (fq468-ddr-fill-pin 'size-seen sealed outs))
                (fq468-bank-post-fill-window post-clocks (,post) (,post-constraints) ,@write-args sealed envs outs)
                (equal (fq468-after-clocks post-clocks sealed) dispatch))))
       (local (defthm ,phase-agrees
         (equal (cadr (hons-get 'phase-seen (,allocation-map))) (cadr (hons-get 'phase-seen (,gate))))
         :hints (("Goal" :in-theory (enable ,allocation-map ,gate)))
         :rule-classes nil))
       (defthm ,read-ready
         (implies (fq468-auth-bank-readable-word (,gate) (,storage) k outs)
                  (equal (fq468-auth-bank-pin (,allocation-map) 'phase-seen k outs) 9))
         :hints (("Goal" :use ,phase-agrees
                  :in-theory (e/d (fq468-auth-bank-readable-word fq468-auth-bank-pin ,allocation-map ,gate)
                                  (lhs-eval-zx nth unsigned-byte-p unsigned-4vec-p fq468-auth-bank-cell))))
         :rule-classes nil)
       (defthm ,proof
         (let* ((outs (fq468-outputs envs initst))
                (address (fq468-auth-request-write-pin 'address-seen admission outs))
                (offset (fq468-bank-last-allocation-offset epoch-clocks (,allocation-map) epoch-start outs))
                (allocation (fq468-after-clocks offset epoch-start))
                (before (fq468-ddr-fill-return-offset (loghead 7 address) fill-clocks (+ 2 allocation) outs))
                (tail (- (- fill-clocks before) 1)))
           (implies (,epoch dispatch-clocks stalls epoch-clocks epoch-start fill-clocks post-clocks admission envs outs image)
                    (and (natp offset) (< offset epoch-clocks)
                         (equal (fq468-auth-bank-pin (,allocation-map) 'assign-seen allocation outs) 1)
                         (natp before) (< before fill-clocks)
                         (,existing-window dispatch-clocks stalls before tail post-clocks admission allocation envs outs image))))
         :hints (("Goal"
                  :use ((:instance ,read-ready (k ,dispatch) (outs ,outs))
                        (:instance ,select (n epoch-clocks) (k epoch-start))
                        (:instance bitops::unsigned-byte-p-of-loghead
                          (acl2::size 7) (acl2::size1 7) (acl2::i (fq468-auth-request-write-pin 'address-seen admission ,outs)))
                        (:instance fq468-g50-bank-whole-fill-selects-and-qualifies-the-read-row
                          (k ,alloc) (row ,row) (bank ,bank) (route (,route)) (route-constraints (,route-constraints))
                          (state-map (,state-map)) (state-constraints (,state-constraints))
                          (write-map (,write-map)) (write-constraints (,write-constraints)) (port-constraints (,port-constraints))))
                  :in-theory (e/d (,epoch ,boundary ,existing-window ,calendar fq468-bank-model-read-time unsigned-byte-p integer-range-p)
                                  (fq468-outputs fq468-after-clocks fq468-auth-request-write-pin fq468-auth-bank-pin fq468-ddr-fill-pin
                                   fq468-bank-last-allocation-offset fq468-bank-qualified-allocation-window fq468-ddr-fill-return-offset
                                   fq468-bank-ddr-allocation-clock fq468-bank-whole-fill-window fq468-ordered-ddr-image-window
                                   fq468-bank-ddr-fill-window fq468-bank-ddr-fill-clock fq468-bank-loaded-fill-window
                                   fq468-bank-post-fill-window fq468-ddr-model-return fq468-bank-write-samples-agree
                                   fq468-clock fq468-auth-bank-readable-word fq468-weight-service-address-p fq468-weight-dispatch-sample
                                   fq468-auth-bank-reply-clock fq468-auth-bank-stall-window fq468-bank-response-service-ready
                                   bitops::unsigned-byte-p-of-loghead loghead logtail))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-define-complete-weight-bank-epoch 0)
(fq468-define-complete-weight-bank-epoch 1)
(fq468-define-complete-weight-bank-epoch 2)
(fq468-define-complete-weight-bank-epoch 3)

(defund fq468-weight-allocation-map (bank)
  (case bank
    (0 (fq468-auth-bank-allocation-0-fsm-output-map))
    (1 (fq468-auth-bank-allocation-1-fsm-output-map))
    (2 (fq468-auth-bank-allocation-2-fsm-output-map))
    (3 (fq468-auth-bank-allocation-3-fsm-output-map))
    (otherwise nil)))

(defund fq468-weight-complete-bank-epoch (bank dispatch-clocks stalls epoch-clocks epoch-start fill-clocks
                                              post-clocks admission envs outs image)
  (case bank
    (0 (fq468-weight-complete-bank-epoch-0 dispatch-clocks stalls epoch-clocks epoch-start fill-clocks post-clocks admission envs outs image))
    (1 (fq468-weight-complete-bank-epoch-1 dispatch-clocks stalls epoch-clocks epoch-start fill-clocks post-clocks admission envs outs image))
    (2 (fq468-weight-complete-bank-epoch-2 dispatch-clocks stalls epoch-clocks epoch-start fill-clocks post-clocks admission envs outs image))
    (3 (fq468-weight-complete-bank-epoch-3 dispatch-clocks stalls epoch-clocks epoch-start fill-clocks post-clocks admission envs outs image))
    (otherwise nil)))

(defund fq468-selected-bank-allocation-clock (bank epoch-clocks epoch-start outs)
  (fq468-after-clocks (fq468-bank-last-allocation-offset epoch-clocks (fq468-weight-allocation-map bank) epoch-start outs)
                      epoch-start))

(defund fq468-selected-bank-fill-offset (fill-clocks allocation admission outs)
  (let ((row (loghead 7 (fq468-auth-request-write-pin 'address-seen admission outs))))
    (fq468-ddr-fill-return-offset row fill-clocks (+ 2 allocation) outs)))

(defthm fq468-g50-complete-bank-epoch-builds-the-read-and-reply-window
  (let* ((outs (fq468-outputs envs initst))
         (offset (fq468-bank-last-allocation-offset epoch-clocks (fq468-weight-allocation-map bank) epoch-start outs))
         (allocation (fq468-selected-bank-allocation-clock bank epoch-clocks epoch-start outs))
         (before (fq468-selected-bank-fill-offset fill-clocks allocation admission outs))
         (tail (- (- fill-clocks before) 1)))
    (implies (fq468-weight-complete-bank-epoch bank dispatch-clocks stalls epoch-clocks epoch-start fill-clocks
                                              post-clocks admission envs outs image)
             (and (natp offset) (< offset epoch-clocks)
                  (equal (fq468-auth-bank-pin (fq468-weight-allocation-map bank) 'assign-seen allocation outs) 1)
                  (natp before) (< before fill-clocks)
                  (fq468-weight-bank-read-and-reply-window bank dispatch-clocks stalls before tail
                                                           post-clocks admission allocation envs outs image))))
  :hints (("Goal"
           :use (fq468-g50-complete-bank-epoch-supplies-its-weight-witness-0
                 fq468-g50-complete-bank-epoch-supplies-its-weight-witness-1
                 fq468-g50-complete-bank-epoch-supplies-its-weight-witness-2
                 fq468-g50-complete-bank-epoch-supplies-its-weight-witness-3)
           :in-theory (e/d (fq468-weight-complete-bank-epoch fq468-weight-allocation-map fq468-weight-bank-read-and-reply-window
                            fq468-selected-bank-allocation-clock fq468-selected-bank-fill-offset)
                           (fq468-weight-complete-bank-epoch-0 fq468-weight-complete-bank-epoch-1
                            fq468-weight-complete-bank-epoch-2 fq468-weight-complete-bank-epoch-3
                            fq468-weight-bank-read-and-reply-window-0 fq468-weight-bank-read-and-reply-window-1
                            fq468-weight-bank-read-and-reply-window-2 fq468-weight-bank-read-and-reply-window-3
                            fq468-auth-bank-allocation-0-fsm-output-map fq468-auth-bank-allocation-1-fsm-output-map
                            fq468-auth-bank-allocation-2-fsm-output-map fq468-auth-bank-allocation-3-fsm-output-map
                            fq468-outputs fq468-bank-last-allocation-offset fq468-after-clocks fq468-auth-request-write-pin
                            fq468-ddr-fill-return-offset fq468-auth-bank-pin loghead))
           :do-not-induct t))
  :rule-classes nil)
