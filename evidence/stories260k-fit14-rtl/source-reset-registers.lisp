(in-package "SV")
(include-book "source-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Every register here participates in the reference's initial protocol or cursor
; state. Uninitialized scratch storage remains arbitrary at reset.
(defund s260-reset-registers ()
  (append '("rx_index" "opcode" "low_byte" "high_byte" "checksum" "tx_index" "sending"
            "length" "cached" "response_kind" "response_low" "response_high" "response_crc")
          (s260-child-paths '("core") '("busy" "fault" "pc" "age" "ii" "jj" "kk" "ell" "pos" "last_q"))
          (s260-child-paths '("rx") (strip-cars *s14-rx-fields*))
          (s260-child-paths '("tx") '("counter_q" "bit_q" "shift_q" "busy_q"))))
(defund s260-reset-register-keys () (s260-path-keys (s260-reset-registers)))
(defund s260-reset-register-values ()
  (append (repeat 23 0) (car *s14-reset-front*) '(0 0 1023 0)))
(defund s260-reset-register-snapshot ()
  (pairlis$ (s260-reset-register-keys) (s260-reset-register-values)))
(defconst *s260-reset-past* (make-svar :name "rst_n" :delay 1))
(defconst *s260-register-reset-context* (cons (cons *s260-reset-past* 0) *s260-reset-high-context*))
(defthmd s260-checked-low-reset-sample
  (s260-checked-port-p *s260-reset-past* (car (s260-machine)) *s260-reset-low-pins* 0)
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e s260-checked-port-p))
                                           (theory 'minimal-theory)))))
(defthmd s260-low-registers-reset-pin
  (equal (svex-env-lookup *s260-reset-past* (mv-nth 0 (s260-service-half-clock prior 0 0 rx fixed))) 0)
  :hints (("Goal" :use (s260-checked-low-reset-sample s260-low-driving-agrees
                        (:instance s260-checked-port-denotes (key *s260-reset-past*) (expected 0)
                         (equations (car (s260-machine))) (bindings *s260-reset-low-pins*)
                         (env (s260-driving-env prior 0 0 rx fixed))))
           :in-theory (union-theories '(s260-half-from-driving-env mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
(defthmd s260-lookup-high-reset-past
  (equal (svex-env-lookup *s260-reset-past* (s260-driving-env prior 1 0 rx fixed))
         (svex-env-lookup *s260-reset-past* prior))
  :hints (("Goal" :in-theory (enable s260-driving-env svex-env-lookup svex-env-boundp
                                      s260-absent-extracted-key))))
(defthmd s260-extended-high-agrees
  (implies (and (equal (svex-env-lookup *s260-clock-past* prior) 0)
                (equal (svex-env-lookup *s260-reset-past* prior) 0))
           (s260-binding-agrees-p *s260-register-reset-context* (s260-driving-env prior 1 0 rx fixed)))
  :hints (("Goal" :use (s260-high-driving-agrees s260-lookup-high-reset-past)
           :expand ((:free (env) (s260-binding-agrees-p *s260-register-reset-context* env)))
           :in-theory (union-theories '((:e car) (:e cdr) (:e atom) (:e consp) (:e svar-p)
                                        (:e integerp)) (theory 'minimal-theory)))))
(defthmd s260-check-reset-registers
  (s260-checked-outputs-p (cadr (s260-machine)) (s260-reset-register-keys)
                          *s260-register-reset-context* (s260-reset-register-snapshot))
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e cdr)
                         (:e s260-reset-register-keys) (:e s260-reset-register-snapshot)
                         (:e s260-checked-outputs-p))
                         (theory 'minimal-theory)))))
(defthmd s260-reset-registers-at-high-phase
  (implies (and (equal (svex-env-lookup *s260-clock-past* before) 0)
                (equal (svex-env-lookup *s260-reset-past* before) 0))
    (equal (svex-env-extract (s260-reset-register-keys)
                            (mv-nth 1 (s260-service-half-clock before 1 0 rx fixed)))
           (s260-reset-register-snapshot)))
  :hints (("Goal" :use (s260-check-reset-registers
                       (:instance s260-extended-high-agrees (prior before))
                       (:instance s260-checked-outputs-denote (alist (cadr (s260-machine)))
                         (keys (s260-reset-register-keys)) (bindings *s260-register-reset-context*)
                         (expected (s260-reset-register-snapshot))
                         (env (s260-driving-env before 1 0 rx fixed))))
            :in-theory (union-theories '(s260-half-from-driving-env mv-nth (:e zp) car-cons cdr-cons)
                                       (theory 'minimal-theory)))))
(defthm stories260k-rtl-reset-initializes-service-parser-uarts-and-core-cursor
  (equal (svex-env-extract (s260-reset-register-keys)
                          (mv-nth 2 (s260-service-rise prior (list 0 rx) fixed)))
         (s260-reset-register-snapshot))
  :hints (("Goal" :use (s260-low-reset-clock s260-low-registers-reset-pin
                        (:instance s260-reset-registers-at-high-phase
                           (before (mv-nth 0 (s260-service-half-clock prior 0 0 rx fixed)))))
           :in-theory (union-theories '(s260-service-rise s260-half-shape mv-nth
                   (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
