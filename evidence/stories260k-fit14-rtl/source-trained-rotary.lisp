(in-package "SV")

(include-book "source-exponential-port" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s260-board-prom-event (state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((mv (vl::vl-loadresult src) state) (vl::vl-load *s260-source-loadconfig*))
       ((mv err board & bad) (vl::vl-design->sv-design "stories260k_board" src.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (er soft 's260-board-prom-event "Source board elaboration failed."))
       (mods (design->modalist board)) (core (s260-child-module "core" *s14-service* mods))
       (mem (s260-child-module "rotary_rom" core mods))
       ((unless mem) (er soft 's260-board-prom-event "Missing rotary ROM instance.")))
    (value `(defconst *s260-board-prom* ',mem))))
(make-event (s260-board-prom-event state))
(defund s260-rotary-read-form ()
  (b* ((bindings '(("awidth" . 10) ("AD" . "AD") ("ram_MEM" . "ram_MEM"))))
    (with-fast-alist bindings (svex-rewrite-top (svex-compose (s14-module-driver "mem_t" 16 *s260-board-prom*) bindings)))))
(defund s260-rotary-output-form ()
  (b* ((env (list (cons "CLK" 1) (s14-old-pin "CLK" 0) (cons "grstn" 1) (s14-old-pin "grstn" 1)
                  (s14-old-pin "RESET" 0) (s14-old-pin "CE" "CE") (s14-old-pin "mem_t" (s260-rotary-read-form))
                  (s14-old-pin "bp_reg_sync" "DO")))
       (bp (with-fast-alist env (svex-rewrite-top (svex-compose (s14-module-driver "bp_reg_sync" 32 *s260-board-prom*) env))))
       (reg (svex-rewrite-top (svex-compose (s14-module-driver "bp_reg" 32 *s260-board-prom*) (list (cons "bp_reg_sync" bp))))))
    (svex-rewrite-top (svex-compose (s14-module-driver "DO" 32 *s260-board-prom*) (list (cons "bp_reg" reg))))))
(defconst *s260-rotary-names* '("AD" "ram_MEM" "CE" "DO"))
(defund s260-rotary-paths (names) (s260-child-paths '("core" "rotary_rom") names))
(defund s260-rotary-context ()
  (cons '("clk" . 0) (pairlis$ (s260-path-keys (s260-rotary-paths '("awidth"))) '(10))))

(defthmd s260-rotary-source-check
  (and (s260-configured-port-step-okp (s260-rotary-paths '("DO")) (s260-rotary-paths *s260-rotary-names*) *s260-rotary-names*
              (list (s260-rotary-output-form)) (s260-rom-probe-table) (car (s260-machine)) (s260-rotary-context))
       (s260-bound-fixed-words-p (cdr (s260-rotary-context)) (s260-source-configuration))
       (s260-rom-contact-list-p (s260-rotary-paths *s260-rotary-names*))
       (s260-projected-paths-known-p (s260-rotary-paths '("DO")) (s260-instrumented-ports)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-configured-port-step-okp) (:e s260-rotary-paths) (:e s260-rotary-output-form)
                     (:e s260-rotary-context) (:e s260-source-configuration) (:e s260-rom-probe-table) (:e s260-machine) (:e car) (:e cdr)
                     (:e s260-bound-fixed-words-p) (:e s260-rom-contact-list-p) (:e s260-projected-paths-known-p) (:e s260-instrumented-ports) (:e cons))
                    (theory 'minimal-theory)))))
(defthmd s260-rotary-context-with-clock
  (equal (cons '("clk" . 0) (cdr (s260-rotary-context))) (s260-rotary-context))
  :hints (("Goal" :in-theory (enable s260-rotary-context))))
(defthmd s260-rotary-source-edge
  (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
      (equal (s260-port-values (s260-rotary-paths '("DO")) post)
             (svexlist-eval (list (s260-rotary-output-form))
                (pairlis$ *s260-rotary-names* (s260-rom-values (s260-rotary-paths *s260-rotary-names*) pre fixed))))))
  :hints (("Goal" :use (s260-rotary-source-check
             (:instance s260-bound-low-clock-and-fixed-words (al (cdr (s260-rotary-context)))
                     (fixed (s260-source-configuration)) (rst (car pins)) (rx (cadr pins)))
             (:instance s260-configured-port-step-denotes (outputs (s260-rotary-paths '("DO"))) (inputs (s260-rotary-paths *s260-rotary-names*))
                (locals *s260-rotary-names*) (exprs (list (s260-rotary-output-form))) (table (s260-rom-probe-table)) (next (car (s260-machine)))
                (bindings (s260-rotary-context)) (fixed (s260-source-configuration)) (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-rotary-context-with-clock s260-instrumented-rise s260-promoted-rom-inputs s260-rom-table-shares-outputs
                      mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-rotary-data-bits () (svex-call 'partsel (list 0 16 (s260-rotary-output-form))))
(defund s260-rotary-read-bindings (i)
  (list (cons "CE" 1) (cons "AD" (svex-quote (* 16 (nfix i)))) (cons "ram_MEM" (svex-quote (s260-rom-bit-image :rotary)))))
(defund s260-specialized-rotary-data (i)
  (let ((bindings (s260-rotary-read-bindings i)))
    (with-fast-alist bindings (svex-rewrite-top (svex-compose (s260-rotary-data-bits) bindings)))))
(defund s260-rotary-entry-checked-p (i)
  (equal (s260-specialized-rotary-data i) (svex-quote (loghead 16 (nth i (s260-trained-rom-words :rotary))))))
(defun s260-rotary-image-checked-p (n)
  (declare (xargs :measure (nfix n) :hints (("Goal" :in-theory (disable s260-rotary-entry-checked-p)))))
  (if (zp n) t (and (s260-rotary-entry-checked-p (1- n)) (s260-rotary-image-checked-p (1- n)))))
(defthmd s260-rotary-entry-member
  (implies (and (natp i) (natp n) (< i n) (s260-rotary-image-checked-p n)) (s260-rotary-entry-checked-p i))
  :hints (("Goal" :induct (s260-rotary-image-checked-p n) :in-theory (disable s260-rotary-entry-checked-p))))
(defthmd s260-every-rotary-entry-checked
  (implies (and (natp i) (< i 1024)) (s260-rotary-entry-checked-p i))
  :hints (("Goal" :use ((:instance s260-rotary-entry-member (n 1024)))
           :in-theory (union-theories '((:e natp) (:e s260-rotary-image-checked-p)) (theory 'minimal-theory)))))

(defund s260-rotary-enabled-env (i old)
  (pairlis$ *s260-rotary-names* (list (* 16 i) (s260-rom-bit-image :rotary) 1 old)))
(defthmd s260-rotary-address-bindings-agree
  (implies (natp i)
    (s260-binding-agrees-p (s260-rotary-read-bindings i) (s260-rotary-enabled-env i old)))
  :hints (("Goal" :in-theory (e/d (s260-binding-agrees-p s260-rotary-read-bindings s260-rotary-enabled-env
                svex-env-lookup svex-quote 4vec-p-when-integerp pairlis$ natp) (s260-rom-bit-image (:e s260-rom-bit-image))))))
(defthmd s260-rotary-specialization-denotes
  (implies (s260-binding-agrees-p (s260-rotary-read-bindings i) env)
    (equal (svex-eval (s260-specialized-rotary-data i) env) (svex-eval (s260-rotary-data-bits) env)))
  :hints (("Goal" :in-theory (enable s260-specialized-rotary-data s260-known-bindings-evaluate s260-agreeing-bindings-equivalent))))
(defthmd s260-low-word-evaluation
  (equal (svex-eval (svex-call 'partsel (list 0 16 x)) env) (4vec-part-select 0 16 (svex-eval x env)))
  :hints (("Goal" :in-theory (e/d (svexlist-eval svex-apply svex-eval-of-svex-call) (svex-eval 4vec-part-select)))))
(defthmd s260-integer-quote-value
  (implies (integerp word) (equal (svex-eval (svex-quote word) env) word))
  :hints (("Goal" :expand ((svex-eval (svex-quote word) env))
            :in-theory (enable 4vec-p-when-integerp))))
(defthmd s260-rotary-low-bits-denote
  (equal (svex-eval (s260-rotary-data-bits) env) (4vec-part-select 0 16 (svex-eval (s260-rotary-output-form) env)))
  :hints (("Goal" :in-theory (union-theories '(s260-rotary-data-bits s260-low-word-evaluation) (theory 'minimal-theory)))))
(defthmd s260-rotary-read-selected
  (implies (and (natp i) (< i 1024))
    (equal (4vec-part-select 0 16 (svex-eval (s260-rotary-output-form) (s260-rotary-enabled-env i old)))
           (loghead 16 (nth i (s260-trained-rom-words :rotary)))))
  :hints (("Goal" :use (s260-every-rotary-entry-checked
             (:instance s260-rotary-specialization-denotes (env (s260-rotary-enabled-env i old)))
             (:instance s260-rotary-low-bits-denote (env (s260-rotary-enabled-env i old))))
           :in-theory (union-theories '(s260-rotary-entry-checked-p s260-rotary-address-bindings-agree
              s260-integer-quote-value (:type-prescription acl2::loghead-type))
                    (theory 'minimal-theory)))))

(defthmd s260-rotary-physical-input-env
  (implies (and (equal (s260-pin '("core" "rotary_rom" . "AD") pre) (* 16 i))
                (equal (s260-pin '("core" "rotary_rom" . "CE") pre) 1))
    (equal (pairlis$ *s260-rotary-names* (s260-rom-values (s260-rotary-paths *s260-rotary-names*) pre (s260-source-configuration)))
           (s260-rotary-enabled-env i (s260-pin '("core" "rotary_rom" . "DO") pre))))
  :hints (("Goal" :use (s260-configured-image-probes)
            :in-theory (union-theories '(s260-rom-values s260-rotary-enabled-env (:e s260-rotary-paths)
                (:e endp) (:e car) (:e cdr) (:e member-equal)) (theory 'minimal-theory)))))
(defthmd s260-pin-word-signed-rotary
  (implies (and (signed-byte-p 16 word) (equal (4vec-part-select 0 16 raw) (loghead 16 word)))
           (equal (s260-pin-word raw 16 t) word))
  :hints (("Goal" :in-theory (enable s260-pin-word))))
(defthm stories260k-rtl-rotary-port-returns-the-signed-trained-word-at-every-legal-address
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration))))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (natp i) (< i 1024)
                  (equal (s260-pin '("core" "rotary_rom" . "AD") pre) (* 16 i)) (equal (s260-pin '("core" "rotary_rom" . "CE") pre) 1))
       (equal (s260-pin-word (s260-pin '("core" "rotary_rom" . "DO") post) 16 t)
              (nth i (s260-trained-rom-words :rotary)))))
  :hints (("Goal" :use (s260-rotary-source-edge s260-rotary-and-exponential-logical-addresses
                (:instance s260-rotary-physical-input-env (pre (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
                (:instance s260-rotary-read-selected (old (s260-pin '("core" "rotary_rom" . "DO")
                            (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
                (:instance s260-pin-word-signed-rotary (word (nth i (s260-trained-rom-words :rotary)))
                   (raw (s260-pin '("core" "rotary_rom" . "DO") (mv-nth 2 (s260-instrumented-rise prior pins (s260-source-configuration)))))))
            :in-theory (union-theories '(s260-one-expression-value s260-pin s260-port-values (:e s260-rotary-paths) (:e svar)
                         (:e car) (:e cdr) (:e endp) car-cons cdr-cons cons-equal) (theory 'minimal-theory))))
  :rule-classes nil)
