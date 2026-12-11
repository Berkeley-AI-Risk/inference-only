(in-package "SV")
(include-book "source-sampler-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-rx-contact-paths*
  '(("rx" . "state_q") ("rx" . "counter_q") ("rx" . "bit_q") ("rx" . "shift_q")
    ("rx" . "serial_meta_q") ("rx" . "serial_sync_q") "rx_valid" "rx_byte"))

(defconst *s03-rx-local-equations*
  (s14-module-equations *s14-rx-fields* (nth 4 *s03-source-modules*)))

(defconst *s03-rx-service-substitution*
  (list* (cons "clk" 1) (s14-old-pin "clk" 0)
         (pairlis$ (append (list "rst_n" (make-svar :name "rst_n" :delay 1)
                                 (make-svar :name "serial_i" :delay 1))
                           (s03-delay-keys (strip-cars *s14-rx-fields*)))
                   (s03-service-low-equations
                    (append '("rst_n" "rst_n" "uart_rx") *s03-rx-contact-paths*)))))

(defconst *s03-rx-service-equations*
  (with-fast-alist *s03-rx-service-substitution*
    (svexlist-rewrite-top (svexlist-compose *s03-rx-local-equations* *s03-rx-service-substitution*))))

(defthm stories260k-fit03-source-measured-receiver-registers-obey-the-uart-equations
  (equal (svexlist-eval (s03-service-high-equations *s03-rx-contact-paths*) env)
         (svexlist-eval *s03-rx-service-equations* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-high-equations *s03-rx-contact-paths*))
                            (ys *s03-rx-service-equations*)))
           :in-theory (union-theories
                       '((:e s03-service-high-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)
