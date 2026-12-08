(in-package "SV")

(include-book "source-rom-images" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cache-planes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-slow-engines" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s260-rom-config-names* '(("core" . "weight_rom") ("core" "exponential" . "endpoint_value")
          ("core" "exponential" . "value_mem") ("core" "rotary_rom" . "awidth") ("core" "rotary_rom" . "ram_MEM")))
(defund s260-rom-probe-table ()
  (let ((keys (s260-path-keys *s260-rom-config-names*)))
    (append (s260-instrumented-ports) (pairlis$ keys (svarlist->svexes keys)))))
(defund s260-weight-row-form ()
  (s14-node "weight_q" 10 (acons "clk" 1
        (s14-delay '(("clk" . 0) ("weight_read" . "en") ("weight_addr" . "a") ("weight_rom" . "m") ("weight_q" . "old"))))))
(defconst *s260-weight-ports* '(("core" . "weight_read") ("core" . "weight_addr") ("core" . "weight_rom") ("core" . "weight_q")))

(defthmd s260-rom-table-keeps-service-contacts
  (implies (svex-lookup key (s260-instrumented-ports))
           (equal (svex-env-lookup key (svex-alist-eval (s260-rom-probe-table) env))
                  (svex-env-lookup key (svex-alist-eval (s260-instrumented-ports) env))))
  :hints (("Goal" :in-theory (union-theories '(s260-rom-probe-table svex-lookup-of-append svex-env-lookup-of-svex-alist-eval)
                                      (theory 'minimal-theory)))))
(defthmd s260-svex-variable-lookup
  (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
  :hints (("Goal" :expand ((svex-eval (svex-var key) env)))))
(defthmd s260-static-rom-probe
  (implies (equal (svex-lookup key (s260-rom-probe-table)) (svex-var key))
           (equal (svex-env-lookup key (svex-alist-eval (s260-rom-probe-table) env)) (svex-env-lookup key env)))
  :hints (("Goal" :in-theory (union-theories '(svex-env-lookup-of-svex-alist-eval s260-svex-variable-lookup (:type-prescription svex-var)) (theory 'minimal-theory)))))
(defund s260-rom-port (name env) (s260-pin name (svex-alist-eval (s260-rom-probe-table) env)))
(defund s260-full-port (name env) (s260-pin name (svex-alist-eval (s260-instrumented-ports) env)))
(defthmd s260-rom-port-is-measured
  (implies (svex-lookup (make-svar :name name) (s260-instrumented-ports))
           (equal (s260-rom-port name env) (s260-full-port name env)))
  :hints (("Goal" :in-theory (union-theories '(s260-rom-port s260-full-port s260-pin s260-rom-table-keeps-service-contacts)
                                            (theory 'minimal-theory)))))
(defthmd s260-fixed-rom-port-agrees
  (implies (and (member-equal name *s260-rom-config-names*)
                (equal (svex-lookup (make-svar :name name) (s260-rom-probe-table)) (svex-var (make-svar :name name))))
    (equal (s260-rom-port name (s260-driving-env prior level rst rx fixed)) (s260-pin name fixed)))
  :hints (("Goal" :use ((:instance s260-static-rom-probe (key (make-svar :name name)) (env (s260-driving-env prior level rst rx fixed)))
                        (:instance s260-configured-input-visible (key (make-svar :name name))))
           :in-theory (union-theories '(s260-pin s260-rom-port member-equal (:e svar) (:e svar-p) (:e svarlist-fix)
                         (:e s260-path-keys) (:e member-equal) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                                   (theory 'minimal-theory)))))
(defthmd s260-checked-weight-step
  (s260-configured-port-step-okp '(("core" . "weight_q")) *s260-weight-ports* '("en" "a" "m" "old")
                    (list (s260-weight-row-form)) (s260-rom-probe-table) (car (s260-machine)) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-configured-port-step-okp) (:e s260-weight-row-form)
                    (:e s260-rom-probe-table) (:e s260-machine) (:e car)) (theory 'minimal-theory)))))
(defthm s260-checked-weight-probe-keys
  (and (svex-lookup (make-svar :name '("core" . "weight_read")) (s260-instrumented-ports))
       (svex-lookup (make-svar :name '("core" . "weight_addr")) (s260-instrumented-ports))
       (svex-lookup (make-svar :name '("core" . "weight_q")) (s260-instrumented-ports))
       (equal (svex-lookup (make-svar :name '("core" . "weight_rom")) (s260-rom-probe-table))
              (svex-var (make-svar :name '("core" . "weight_rom")))))
  :hints (("Goal" :in-theory (union-theories '((:e svex-lookup) (:e svar) (:e svex-var)
                    (:e s260-instrumented-ports) (:e s260-rom-probe-table)) (theory 'minimal-theory))))
  :rule-classes nil)


(defthmd s260-weight-register-followed
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed))
       (en (s260-core-pin "weight_read" pre)) (a (s260-core-pin "weight_addr" pre)) (old (s260-core-pin "weight_q" pre))
       (m (s260-pin '("core" . "weight_rom") fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
      (equal (s260-core-pin "weight_q" post)
             (svex-eval (s260-weight-row-form) (pairlis$ '("en" "a" "m" "old") (list en a m old))))))
  :hints (("Goal" :use (s260-checked-weight-probe-keys s260-checked-weight-step (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins)))
                    (:instance s260-configured-port-step-denotes (outputs '(("core" . "weight_q"))) (inputs *s260-weight-ports*)
                     (locals '("en" "a" "m" "old")) (exprs (list (s260-weight-row-form))) (table (s260-rom-probe-table))
                     (next (car (s260-machine))) (bindings '(("clk" . 0))) (rst (car pins)) (rx (cadr pins)))
                    (:instance s260-fixed-rom-port-agrees (name '("core" . "weight_rom")) (level 0) (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-instrumented-rise s260-core-pin s260-pin s260-rom-port s260-full-port
                    s260-port-values s260-rom-table-keeps-service-contacts mv-nth (:e zp) car-cons cdr-cons cons-equal
                    s260-one-expression-value (:e svar) (:e svex-var) (:e member-equal) (:e endp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-weight-physical-array-expression
  (implies (and (4vec-p en) (4vec-p a) (4vec-p m) (4vec-p old))
    (equal (svex-eval (s260-weight-row-form) (pairlis$ '("en" "a" "m" "old") (list en a m old)))
           (cadr (s260-array-transition 10 260032 18 m old en a 0 0 0))))
  :hints (("Goal" :in-theory (e/d ((:e s260-weight-row-form) s260-array-transition s260-array-offset s260-array-address svex-eval
            svexlist-eval svex-apply pairlis$ svex-env-lookup)
           (4vec-?* 4vec-concat 4vec-minus 4vec-times 4vec-part-select)))))

(defthmd s260-configured-image-probes
  (and (equal (s260-pin '("core" . "weight_rom") (s260-source-configuration)) (s260-rom-bit-image :weights))
       (equal (s260-pin '("core" "exponential" . "value_mem") (s260-source-configuration)) (s260-rom-bit-image :exp))
       (equal (s260-pin '("core" "exponential" . "endpoint_value") (s260-source-configuration)) (nth 4096 (s260-trained-rom-words :exp)))
       (equal (s260-pin '("core" "rotary_rom" . "ram_MEM") (s260-source-configuration)) (s260-rom-bit-image :rotary)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-pin) (:e s260-source-configuration) (:e s260-rom-bit-image)
             (:e nth) (:e s260-trained-rom-words)) (theory 'minimal-theory)))))
(defthmd s260-numeric-image-word
  (implies (and (posp w) (posp n) (natp i) (< i n) (integerp m))
    (equal (s260-memory-word w n i m) (loghead w (logtail (* w (- (1- n) i)) m))))
  :hints (("Goal" :nonlinearp t :in-theory (enable s260-memory-word 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec))))
(defthmd s260-measured-word-is-four-state
  (and (4vec-p (s260-core-pin name s)) (4vec-p (s260-pin name s)))
  :hints (("Goal" :in-theory (enable s260-core-pin s260-pin))))
(defthmd s260-weight-read-or-hold
  (let ((value (svex-eval (s260-weight-row-form) (pairlis$ '("en" "a" "m" "old") (list en a m old)))))
    (implies (and (4vec-p a) (4vec-p old) (4vec-p m) (bitp en)
                  (implies (equal en 1) (and (unsigned-byte-p 18 a) (< a 260032))))
       (equal value (if (equal en 1) (s260-memory-word 10 260032 a m) (4vec-zero-ext 10 old)))))
  :hints (("Goal" :use (s260-weight-physical-array-expression (:instance s260-array-read-form (w 10) (depth 260032)
              (abits 18) (we 0) (wa 0) (d 0) (q old) (re en) (ra a)))
           :in-theory (union-theories '(bitp (:e 4vec-p) (:e posp) (:e natp)) (theory 'minimal-theory)))))
(defthmd s260-configured-weight-data
  (implies (and (natp a) (< a 260032))
    (equal (s260-memory-word 10 260032 a (s260-pin '("core" . "weight_rom") (s260-source-configuration)))
           (loghead 10 (nth a (s260-trained-rom-words :weights)))))
  :hints (("Goal" :use (s260-configured-image-probes s260-weight-image-at-logical-address
             (:instance s260-numeric-image-word (w 10) (n 260032) (i a) (m (s260-rom-bit-image :weights))))
           :in-theory (union-theories '((:type-prescription s260-rom-bit-image) (:e posp)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-source-weight-port-returns-the-trained-word-at-every-legal-address
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration)))
       (en (s260-core-pin "weight_read" pre)) (a (s260-core-pin "weight_addr" pre)) (old (s260-core-pin "weight_q" pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (bitp en)
                  (implies (equal en 1) (and (natp a) (< a 260032))))
      (equal (s260-core-pin "weight_q" post)
             (if (equal en 1) (loghead 10 (nth a (s260-trained-rom-words :weights))) (4vec-zero-ext 10 old)))))
  :hints (("Goal" :use ((:instance s260-weight-register-followed (fixed (s260-source-configuration)))
                (:instance s260-weight-read-or-hold
                   (a (s260-core-pin "weight_addr" (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
                   (en (s260-core-pin "weight_read" (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
                   (old (s260-core-pin "weight_q" (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
                   (m (s260-pin '("core" . "weight_rom") (s260-source-configuration))))
                (:instance s260-configured-weight-data (a (s260-core-pin "weight_addr" (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))))
           :in-theory (union-theories '(s260-measured-word-is-four-state unsigned-byte-p integer-range-p natp
                     (:e expt)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-interpret-signed-word
  (implies (and (posp w) (signed-byte-p w v))
    (equal (s260-pin-word (loghead w v) w t) v))
  :hints (("Goal" :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                         4vec 4vec->upper 4vec->lower 2vec-p 2vec->val))))
(defthm stories260k-rtl-observed-weight-fetch-is-the-signed-model-coefficient
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration)))
       (a (s260-core-pin "weight_addr" pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (equal (s260-core-pin "weight_read" pre) 1)
                  (natp a) (< a 260032))
      (equal (s260-pin-word (s260-core-pin "weight_q" post) 10 t) (nth a (s260-trained-rom-words :weights)))))
  :hints (("Goal" :use (stories260k-rtl-source-weight-port-returns-the-trained-word-at-every-legal-address
             (:instance s260-weight-image-at-logical-address
               (a (s260-core-pin "weight_addr" (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))))
           :in-theory (union-theories '(s260-interpret-signed-word (:e posp) (:e bitp)) (theory 'minimal-theory))))
  :rule-classes nil)
