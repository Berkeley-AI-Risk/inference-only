(in-package "SV")
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "serial-output/serial-output" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-tx-local-outputs*
  '(("tx" . "counter_q") ("tx" . "bit_q") ("tx" . "shift_q") ("tx" . "busy_q")))
(defconst *s03-tx-child-input-ports* '(("tx" . "byte_valid_i") ("tx" . "byte_i")))
(defconst *s03-tx-primitive-bindings*
  (list* (cons "clk" 1) (s14-old-pin "clk" 0)
         (pairlis$ (append (list "rst_n" (make-svar :name "rst_n" :delay 1))
                           (s03-delay-keys (append '("byte_valid_i" "byte_i") (strip-cars *s14-tx-fields*))))
                   (s03-service-low-equations (append '("rst_n" "rst_n") *s03-tx-child-input-ports*
                                                      *s03-tx-local-outputs*)))))

(defconst *s03-tx-primitive-next*
  (with-fast-alist *s03-tx-primitive-bindings*
    (svexlist-rewrite-top (svexlist-compose *s14-tx-regs* *s03-tx-primitive-bindings*))))

(defthm stories260k-fit03-source-transmitter-registers-follow-the-shared-uart-primitive
  (equal (svexlist-eval (s03-service-high-equations *s03-tx-local-outputs*) env)
         (svexlist-eval *s03-tx-primitive-next* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-high-equations *s03-tx-local-outputs*))
                            (ys *s03-tx-primitive-next*)))
           :in-theory (union-theories '((:e s03-service-high-equations) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-serializer-input-binding*
  (pairlis$ *s14-reply-signals* (s03-service-low-equations *s14-reply-signals*)))

(defconst *s03-serializer-child-inputs*
  (with-fast-alist *s03-serializer-input-binding*
    (svexlist-rewrite-top (svexlist-compose *s14-tx-child-eqs* *s03-serializer-input-binding*))))

(defconst *s03-serializer-next*
  (with-fast-alist *s03-serializer-input-binding*
    (svexlist-rewrite-top (svexlist-compose (take 5 *s14-serializer-eqs*) *s03-serializer-input-binding*))))

(defconst *s03-serializer-control-fields* (take 5 (strip-cars *s14-reply-fields*)))

(defthm stories260k-fit03-source-response-serializer-uses-the-shared-byte-controls
  (and (equal (svexlist-eval (s03-service-low-equations *s03-tx-child-input-ports*) env)
              (svexlist-eval *s03-serializer-child-inputs* env))
       (equal (svexlist-eval (s03-service-high-equations *s03-serializer-control-fields*) env)
              (svexlist-eval *s03-serializer-next* env)))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-low-equations *s03-tx-child-input-ports*))
                            (ys *s03-serializer-child-inputs*))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-high-equations *s03-serializer-control-fields*))
                            (ys *s03-serializer-next*)))
           :in-theory (union-theories '((:e strip-cars) (:e s03-service-low-equations)
                                       (:e s03-service-high-equations) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-serializer-local-crc*
  (cdr (assoc-equal "response_crc"
          (s03-settle-service-drivers '(("response_crc" 8))
            (list* (cons "clk" 1) (s14-old-pin "clk" 0)
                   (s14-delay-vars (s14-symbolic-wires *s14-reply-signals*)))))))

(defconst *s03-serializer-crc-projection*
  (with-fast-alist *s03-serializer-input-binding*
    (svexlist-rewrite-top (svexlist-compose (list *s03-serializer-local-crc*) *s03-serializer-input-binding*))))

(defthm stories260k-fit03-source-response-crc-follows-the-fit03-crc-driver
  (equal (svexlist-eval (s03-service-high-equations '("response_crc")) env)
         (svexlist-eval *s03-serializer-crc-projection* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-high-equations '("response_crc")))
                            (ys *s03-serializer-crc-projection*)))
           :in-theory (union-theories '((:e s03-service-high-equations) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(fgl::def-fgl-thm stories260k-fit03-source-crc-agrees-with-the-shared-serializer-on-defined-bytes
  (implies (and (bitp sending) (unsigned-byte-p 3 index)
                (unsigned-byte-p 8 reply-kind) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                (unsigned-byte-p 8 crc) (bitp respond) (unsigned-byte-p 8 kind)
                (unsigned-byte-p 9 token) (bitp ready) (bitp rst))
    (let ((env (pairlis$ *s14-reply-signals* (list sending index reply-kind lo hi crc respond kind token ready rst))))
      (equal (svex-eval *s03-serializer-local-crc* env)
             (svex-eval (nth 5 *s14-serializer-eqs*) env))))
  :rule-classes nil)

(defconst *s03-tx-output-binding*
  (pairlis$ (strip-cars *s14-tx-fields*) (s03-service-high-equations *s03-tx-local-outputs*)))

(defconst *s03-tx-post-outputs*
  (with-fast-alist *s03-tx-output-binding*
    (svexlist-rewrite-top (svexlist-compose *s14-tx-outputs* *s03-tx-output-binding*))))

(defthm stories260k-fit03-source-tx-wire-and-ready-come-from-the-transmitter-state
  (equal (svexlist-eval (s03-service-high-equations '("tx_ready" "uart_tx")) env)
         (svexlist-eval *s03-tx-post-outputs* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-high-equations '("tx_ready" "uart_tx")))
                            (ys *s03-tx-post-outputs*)))
           :in-theory (union-theories '((:e s03-service-high-equations) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
