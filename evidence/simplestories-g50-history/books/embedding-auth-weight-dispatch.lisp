(in-package "SV")

(include-book "embedding-auth-admitted-metadata"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-capture"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-packed-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-weight-service-address-p (address)
  (and (unsigned-byte-p 18 address)
       (or (< address 211920) (<= 214248 address))))

(local (defthm fq468-weight-service-address-fits-the-dispatch-register
  (implies (fq468-weight-service-address-p address)
           (and (unsigned-byte-p 18 address) (integerp address)))
  :hints (("Goal" :in-theory (enable fq468-weight-service-address-p)))
  :rule-classes nil))

(defund fq468-weight-dispatch-sample (probes constraints k envs outs)
  (and (fq468-clock constraints k envs outs)
       (unsigned-byte-p 1 (fq468-auth-bank-pin probes 'lock-seen k outs))
       (unsigned-byte-p 1 (fq468-auth-bank-pin probes 'fault-seen k outs))
       (unsigned-byte-p 1 (fq468-auth-bank-pin probes 'cancel-seen k outs))
       (unsigned-byte-p 1 (fq468-auth-bank-pin probes 'head-valid-seen k outs))
       (unsigned-byte-p 6 (fq468-auth-bank-pin probes 'pending-seen k outs))
       (unsigned-byte-p 11 (fq468-auth-bank-pin probes 'page-seen k outs))
       (unsigned-byte-p 1 (fq468-auth-bank-pin probes 'verified-seen k outs))
       (unsigned-byte-p 1 (fq468-auth-bank-pin probes 'ready-seen k outs))))

(local (defthm fq468-weight-dispatch-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-weight-row-bits-agree-when-address-bits-agree
  (implies (equal (loghead 18 upper) (loghead 18 lower))
           (equal (loghead 7 upper) (loghead 7 lower)))
  :hints (("Goal"
           :use ((:instance bitops::loghead-of-loghead-1 (bitops::m 7) (bitops::n 18) (bitops::x upper))
                 (:instance bitops::loghead-of-loghead-1 (bitops::m 7) (bitops::n 18) (bitops::x lower)))
           :in-theory (disable bitops::loghead-of-loghead-1 bitops::loghead-of-loghead-2 loghead)))
  :rule-classes nil))

(local (defthm fq468-weight-narrow-row-is-the-low-part-of-the-defined-address
  (implies (integerp (4vec-concat 18 raw-word 0))
           (equal (4vec-concat 7 raw-word 0)
                  (loghead 7 (4vec-concat 18 raw-word 0))))
  :hints (("Goal"
           :use ((:instance fq468-weight-row-bits-agree-when-address-bits-agree
                            (upper (4vec->upper raw-word)) (lower (4vec->lower raw-word))))
           :in-theory (e/d (4vec-concat 4vec-zero-ext 4vec bitops::loghead-of-loghead-1)
                            (loghead))
           :do-not-induct t))))

(defmacro fq468-prove-weight-dispatch (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-WEIGHT-DISPATCH-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-WEIGHT-DISPATCH-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-WEIGHT-DISPATCH-SPEC-" suffix) 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-WEIGHT-DISPATCH-ALGEBRA-" suffix) 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-WEIGHT-DISPATCH-READS-THE-MATCHING-BANK-" suffix) 'fq468))
         (probes (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-WEIGHT-DISPATCH-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-WEIGHT-DISPATCH-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (gate (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (row-wire (intern-in-package-of-symbol (concatenate 'string "FQ468-WEIGHT-DISPATCH-ROW-IS-THE-LOW-HEAD-BITS-" suffix) 'fq468))
         (sample (intern-in-package-of-symbol (concatenate 'string "FQ468-WEIGHT-DISPATCH-SAMPLE-SELECTS-ITS-READ-" suffix) 'fq468))
         (tracked (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ADMITTED-WEIGHT-ADDRESS-REACHES-ITS-BANK-READ-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label sample
          :inputs (("core_clk_i" 0))
          :overrides
          (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
           ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
           ("u_machine.u_auth.cancel_i" cancel :cond cancel-test :output cancel-seen)
           ("u_machine.u_auth.head_valid_q" head-valid :cond head-valid-test :output head-valid-seen)
           ("u_machine.u_auth.head_word" head :cond head-test :output head-seen)
           ("u_machine.u_auth.response_count_q" pending :cond pending-test :output pending-seen)
           (,(concatenate 'string path "page_o") page :cond page-test :output page-seen)
           (,(concatenate 'string path "verified_o") verified :cond verified-test :output verified-seen)
           (,(concatenate 'string path "read_ready_o") ready :cond ready-test :output ready-seen))
          :outputs
          (("u_machine.u_auth.read_fire" dispatch)
           ("u_machine.u_auth.metadata_read" metadata)
           ("u_machine.u_auth.head_bank" response-bank)
           (,(concatenate 'string path "read_valid_i") bank-request)
           (,(concatenate 'string path "read_fire") bank-read)
           (,(concatenate 'string path "read_word_i") row)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (lock fault cancel head-valid head pending page verified ready)
          :unsigned-byte-hyps t :output-vars (dispatch metadata response-bank bank-request bank-read)
          :enable (fq468-weight-service-address-p)
          :hyp (and (fq468-weight-service-address-p head) (equal (loghead 2 (logtail 7 head)) ,bank))
          :concl (and (equal metadata 0) (equal response-bank ,bank)
                       (implies (equal dispatch 1)
                                (and (equal bank-request 1) (equal bank-read 1)
                                     (equal (logtail 7 head) page))))))
       (make-event
        '(def-svtv-to-fsm-thm ,edge
          :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil))
       (local (defthm ,row-wire
         (let ((head (fq468-auth-request-head-pin 'head-seen k outs)))
           (implies (integerp head)
                    (equal (fq468-auth-bank-pin (,gate) 'word-seen k outs) (loghead 7 head))))
         :hints (("Goal"
                  :in-theory (e/d (fq468-auth-request-head-pin fq468-auth-bank-pin
                                   fq468-auth-request-head-fsm-output-map ,gate
                                   lhs-eval-zx)
                                  (nth loghead 4vec-concat 4vec-zero-ext 4vec))))
         :rule-classes nil))
       (local (defthm ,sample
         (let* ((outs (fq468-outputs envs initst))
                (view (,probes))
                (head (fq468-auth-request-head-pin 'head-seen k outs)))
           (implies (and (fq468-weight-dispatch-sample view (,constraints) k envs outs)
                         (fq468-weight-service-address-p head) (equal (loghead 2 (logtail 7 head)) ,bank)
                         (equal (fq468-auth-queue-control-pin 'dispatch-seen k outs) 1))
                    (and (equal (fq468-auth-bank-pin view 'page-seen k outs) (logtail 7 head))
                         (equal (fq468-auth-bank-pin (,gate) 'word-seen k outs) (loghead 7 head))
                         (equal (+ (* 128 (fq468-auth-bank-pin view 'page-seen k outs))
                                   (fq468-auth-bank-pin (,gate) 'word-seen k outs))
                                head)
                         (equal (fq468-auth-bank-pin (,gate) 'request-seen k outs) 1)
                         (equal (fq468-auth-bank-pin (,gate) 'read-fire k outs) 1)
                         (equal (fq468-auth-response-pin 'bank-seen k outs) ,bank)
                         (equal (fq468-auth-response-pin 'metadata-seen k outs) 0))))
         :hints (("Goal"
                  :use ((:instance ,edge (base-cycle k))
                        (:instance fq468-weight-service-address-fits-the-dispatch-register
                          (address (fq468-auth-request-head-pin 'head-seen k (fq468-outputs envs initst))))
                        (:instance ,row-wire (outs (fq468-outputs envs initst)))
                        (:instance qpw-low-tail-reconstruction
                          (width 7) (pos (fq468-auth-request-head-pin 'head-seen k (fq468-outputs envs initst))))
                        (:instance fq468-weight-dispatch-sample-has-no-overrides (samples (nthcdr k envs))))
                  :in-theory (e/d (fq468-weight-dispatch-sample fq468-outputs fq468-clock fq468-auth-bank-pin
                                   fq468-auth-request-head-pin fq468-auth-response-pin fq468-auth-queue-control-pin
                                   ,probes ,gate fq468-auth-request-head-fsm-output-map
                                   fq468-auth-response-source-edge-fsm-output-map fq468-auth-queue-control-fsm-output-map)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   fq468-weight-service-address-p unsigned-byte-p loghead logtail))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,tracked
         (let* ((outs (fq468-outputs envs initst))
                (dispatch (fq468-after-clocks n (+ 2 k)))
                (address (fq468-auth-request-write-pin 'address-seen k outs)))
           (implies (and (fq468-auth-admission-to-dispatch-window n k envs outs)
                         (fq468-weight-service-address-p address) (equal (loghead 2 (logtail 7 address)) ,bank)
                         (fq468-weight-dispatch-sample (,probes) (,constraints) dispatch envs outs))
                    (and (equal (fq468-auth-bank-pin (,probes) 'page-seen dispatch outs) (logtail 7 address))
                         (equal (fq468-auth-bank-pin (,gate) 'word-seen dispatch outs) (loghead 7 address))
                         (equal (+ (* 128 (fq468-auth-bank-pin (,probes) 'page-seen dispatch outs))
                                   (fq468-auth-bank-pin (,gate) 'word-seen dispatch outs))
                                address)
                         (equal (fq468-auth-bank-pin (,gate) 'request-seen dispatch outs) 1)
                         (equal (fq468-auth-bank-pin (,gate) 'read-fire dispatch outs) 1)
                         (equal (fq468-auth-response-pin 'bank-seen dispatch outs) ,bank)
                         (equal (fq468-auth-response-pin 'metadata-seen dispatch outs) 0))))
         :hints (("Goal"
                  :use (fq468-g50-tracked-admission-address-reaches-the-dispatch-register
                        (:instance ,sample (k (fq468-after-clocks n (+ 2 k)))))
                  :in-theory (e/d (fq468-auth-admission-to-dispatch-window fq468-weight-service-address-p)
                                  (fq468-outputs fq468-after-clocks fq468-auth-request-head-pin fq468-auth-request-write-pin
                                   fq468-auth-queue-control-pin fq468-auth-response-pin fq468-auth-bank-pin
                                   fq468-weight-dispatch-sample fq468-auth-request-history-clock fq468-auth-request-head-agrees
                                   fq468-auth-request-survives fq468-auth-request-rank-after unsigned-byte-p loghead logtail))
                  :do-not-induct t))
         :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-weight-dispatch 0)
 (fq468-prove-weight-dispatch 1)
 (fq468-prove-weight-dispatch 2)
 (fq468-prove-weight-dispatch 3))
