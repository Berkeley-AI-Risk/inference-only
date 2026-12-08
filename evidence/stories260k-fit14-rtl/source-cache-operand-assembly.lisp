(in-package "SV")

(include-book "source-rotary-operand-register" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cache-planes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Recover the packed K/V operand and the registered half selection from
; the elaborated source. The low bits of the selected planes make the
; sixteen-bit word consumed by the source argument multiplexer.

(defun s260-cache-concat-plane-bits (paths)
  (if (endp paths)
      0
    (svex-call 'concat
      (list 1 (svex-var (make-svar :name (car paths)))
            (s260-cache-concat-plane-bits (cdr paths))))))

(defund s260-cache-mux-inputs (unit select)
  (cons (cons "core" select)
        (append (s260-bank-plane-ports 16 unit 1 '("DO"))
                (s260-bank-plane-ports 16 unit 0 '("DO")))))

(defund s260-cache-mux-expression (unit select)
  (let* ((bits (s260-cache-concat-plane-bits
                (append (s260-bank-plane-ports 16 unit 1 '("DO"))
                        (s260-bank-plane-ports 16 unit 0 '("DO")))))
         (choice (svex-var (make-svar :name (cons "core" select))))
         (offset (svex-call '* (list 16 (svex-call 'b- (list 1 choice))))))
    (svex-call 'concat
      (list 16 (svex-call 'partsel
                  (list offset 16 (svex-call 'concat (list 32 bits (svex-quote '(-1 . 0))))))
            0))))

(defthmd s260-the-two-cache-word-multiplexers-select-from-the-configured-bit-planes
  (and (s260-projected-circuit-okp '(("core" . "kc_q"))
           (s260-cache-mux-inputs "kc_mem_bank" "kc_selected")
           (s260-path-keys (s260-cache-mux-inputs "kc_mem_bank" "kc_selected"))
           (list (s260-cache-mux-expression "kc_mem_bank" "kc_selected"))
           (s260-instrumented-ports) '(("clk" . 0)))
       (s260-projected-circuit-okp '(("core" . "vc_q"))
           (s260-cache-mux-inputs "vc_mem_bank" "vc_selected")
           (s260-path-keys (s260-cache-mux-inputs "vc_mem_bank" "vc_selected"))
           (list (s260-cache-mux-expression "vc_mem_bank" "vc_selected"))
           (s260-instrumented-ports) '(("clk" . 0))))
  :hints (("Goal" :in-theory (union-theories
                       '((:e s260-projected-circuit-okp) (:e s260-cache-mux-inputs)
                         (:e s260-cache-mux-expression) (:e s260-instrumented-ports)
                         (:e s260-path-keys) (:e cons))
                       (theory 'minimal-theory)))))

(defund s260-cache-selection-inputs (select addr enable)
  (s260-child-paths '("core") (list select addr enable)))

(defund s260-cache-selection-expression ()
  (list (svex-call '?*
          (list "enable" (svex-call 'partsel '(14 1 "addr")) "select"))))

(defthmd s260-cache-half-selection-follows-the-source-fetch-enable
  (and (s260-projected-successor-okp '(("core" . "kc_selected"))
           (s260-cache-selection-inputs "kc_selected" "kc_ra" "kc_re")
           '("select" "addr" "enable") (s260-cache-selection-expression)
           (cadr (s260-machine)) (car (s260-machine)))
       (s260-projected-successor-okp '(("core" . "vc_selected"))
           (s260-cache-selection-inputs "vc_selected" "vc_ra" "vc_re")
           '("select" "addr" "enable") (s260-cache-selection-expression)
           (cadr (s260-machine)) (car (s260-machine))))
  :hints (("Goal" :in-theory (union-theories
                       '((:e s260-projected-successor-okp) (:e s260-cache-selection-inputs)
                         (:e s260-cache-selection-expression) (:e s260-machine) (:e car) (:e cdr))
                       (theory 'minimal-theory)))))

(defund s260-cache-read-word-for-half (unit half)
  (s260-cache-concat-plane-bits (s260-bank-plane-ports 16 unit half '("DO"))))

(defund s260-cache-mux-selects-half-p (unit select half)
  (s260-four-state-list-equal-p
    (s260-specialize-expressions
      (list (s260-cache-mux-expression unit select))
      (list (cons (make-svar :name (cons "core" select)) half)))
    (list (s260-cache-read-word-for-half unit half))))

(defthmd s260-each-binary-cache-selection-returns-that-half
  (and (s260-cache-mux-selects-half-p "kc_mem_bank" "kc_selected" 0)
       (s260-cache-mux-selects-half-p "kc_mem_bank" "kc_selected" 1)
       (s260-cache-mux-selects-half-p "vc_mem_bank" "vc_selected" 0)
       (s260-cache-mux-selects-half-p "vc_mem_bank" "vc_selected" 1))
  :hints (("Goal" :in-theory (union-theories '((:e s260-cache-mux-selects-half-p))
                                               (theory 'minimal-theory)))))

(defund s260-cache-issue-carried-contacts ()
  (append '(("core" . "kc_selected") ("core" . "vc_selected"))
          (s260-all-bank-ports '("DO"))))

(defthmd s260-cache-output-and-select-registers-carry-to-the-next-low-sample
  (and (s260-high-regs-preserved-p (s260-cache-issue-carried-contacts)
                                   (s260-instrumented-ports) (car (s260-machine)))
       (s260-low-regs-ignore-rx-p (s260-cache-issue-carried-contacts) (s260-instrumented-ports)))
  :hints (("Goal" :in-theory (union-theories
                       '((:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p)
                         (:e s260-cache-issue-carried-contacts) (:e s260-instrumented-ports)
                         (:e s260-machine) (:e car))
                       (theory 'minimal-theory)))))

(defund s260-kv-word-output (bank)
  (if (eq bank :kc) "kc_q" "vc_q"))

(defund s260-kv-half-select (bank)
  (if (eq bank :kc) "kc_selected" "vc_selected"))

(defund s260-kv-memory-unit (bank)
  (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))

(defthmd s260-cache-operand-expression-is-measured-from-the-source
  (implies (member-equal bank '(:kc :vc))
    (b* ((unit (s260-kv-memory-unit bank)) (select (s260-kv-half-select bank))
         (inputs (s260-cache-mux-inputs unit select))
         (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
      (equal (s260-core-pin (s260-kv-word-output bank) pre)
             (svex-eval (s260-cache-mux-expression unit select)
                        (pairlis$ (s260-path-keys inputs) (s260-port-values inputs pre))))))
  :hints (("Goal" :cases ((eq bank :kc))
           :use (s260-the-two-cache-word-multiplexers-select-from-the-configured-bit-planes
                 (:instance s260-projected-circuit-denotes
                   (outputs (list (cons "core" (s260-kv-word-output bank))))
                   (inputs (s260-cache-mux-inputs (s260-kv-memory-unit bank) (s260-kv-half-select bank)))
                   (locals (s260-path-keys
                             (s260-cache-mux-inputs (s260-kv-memory-unit bank) (s260-kv-half-select bank))))
                   (exprs (list (s260-cache-mux-expression (s260-kv-memory-unit bank) (s260-kv-half-select bank))))
                   (table (s260-instrumented-ports)) (pins '(("clk" . 0)))
                   (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))
                 (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins))))
           :in-theory
           (union-theories '(s260-kv-word-output s260-kv-half-select s260-kv-memory-unit
                             s260-core-pin s260-pin s260-instrumented-rise s260-one-port-value
                             s260-one-expression-value member-equal eq cons-equal mv-nth
                             (:e equal) (:e zp) car-cons cdr-cons)
                           (theory 'minimal-theory)))))

(defund s260-cache-operand-environment (bank pre)
  (let ((paths (s260-cache-mux-inputs (s260-kv-memory-unit bank)
                                     (s260-kv-half-select bank))))
    (pairlis$ (s260-path-keys paths) (s260-port-values paths pre))))

(defthmd s260-cache-operand-environment-measures-the-selected-half
  (let* ((select (s260-kv-half-select bank))
         (key (make-svar :name (cons "core" select)))
         (half (s260-core-pin select pre)))
    (implies (bitp half)
             (s260-binding-agrees-p (list (cons key half))
                                    (s260-cache-operand-environment bank pre))))
  :hints (("Goal" :in-theory (enable s260-cache-operand-environment s260-cache-mux-inputs
           s260-path-keys s260-port-values s260-core-pin s260-pin
           s260-binding-agrees-p svex-env-lookup bitp))))

(defthmd s260-the-binary-cache-selector-chooses-the-assembled-source-word
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (unit (s260-kv-memory-unit bank)) (select (s260-kv-half-select bank))
       (half (s260-core-pin select pre)))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half))
             (equal (s260-core-pin (s260-kv-word-output bank) pre)
                    (svex-eval (s260-cache-read-word-for-half unit half)
                               (s260-cache-operand-environment bank pre)))))
  :hints (("Goal"
           :cases ((eq bank :kc)
                   (equal (s260-core-pin (s260-kv-half-select bank)
                             (mv-nth 1 (s260-instrumented-rise prior pins fixed))) 0))
           :use (s260-cache-operand-expression-is-measured-from-the-source
                 s260-each-binary-cache-selection-returns-that-half
                 (:instance s260-cache-operand-environment-measures-the-selected-half
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-specialized-expressions-denote
                   (xs (list (s260-cache-mux-expression
                                (s260-kv-memory-unit bank) (s260-kv-half-select bank))))
                   (bindings (list (cons (make-svar :name (cons "core" (s260-kv-half-select bank)))
                                   (s260-core-pin (s260-kv-half-select bank)
                                      (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
                   (env (s260-cache-operand-environment bank
                          (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
                 (:instance s260-four-state-list-equal-denotes
                   (xs (s260-specialize-expressions
                         (list (s260-cache-mux-expression
                                 (s260-kv-memory-unit bank) (s260-kv-half-select bank)))
                         (list (cons (make-svar :name (cons "core" (s260-kv-half-select bank)))
                                     (s260-core-pin (s260-kv-half-select bank)
                                        (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))))
                   (ys (list (s260-cache-read-word-for-half (s260-kv-memory-unit bank)
                               (s260-core-pin (s260-kv-half-select bank)
                                  (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
                   (env (s260-cache-operand-environment bank
                          (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
           :in-theory (union-theories
             '(s260-cache-mux-selects-half-p s260-cache-operand-environment s260-one-expression-value
               s260-kv-memory-unit s260-kv-half-select bitp member-equal eq
               (:e equal) (:e consp) cons-equal car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defun s260-concatenate-cache-output-bits (words)
  (if (endp words) 0
    (4vec-concat 1 (car words) (s260-concatenate-cache-output-bits (cdr words)))))

(defthmd s260-cache-variable-evaluation
  (equal (svex-eval (svex-var variable) env)
         (svex-env-lookup variable env))
  :hints (("Goal" :expand ((svex-eval (svex-var variable) env))
           :in-theory (enable svex-env-fastlookup))))

(defthmd s260-cache-plane-expression-concatenates-the-low-bits-of-the-measured-outputs
  (equal (svex-eval (s260-cache-concat-plane-bits paths) env)
         (s260-concatenate-cache-output-bits (s260-port-values paths env)))
  :hints (("Goal" :induct (s260-cache-concat-plane-bits paths)
           :in-theory (e/d (s260-cache-concat-plane-bits s260-port-values
                            s260-concatenate-cache-output-bits svexlist-eval
                            svex-apply svex-eval-of-svex-call s260-cache-variable-evaluation)
                           (svex-eval 4vec-concat)))))

(defthmd s260-append-one-bit
  (equal (logapp 1 low high)
         (+ (loghead 1 low) (* 2 (ifix high))))
  :hints (("Goal" :use (:instance bitops::logapp** (size 1) (i low) (j high))
           :in-theory (enable bitops::loghead** logcons))))

(defthmd s260-a-known-physical-cache-word-is-the-observers-bit-plane-word
  (implies (natp (s260-bit-plane-word words))
           (equal (s260-concatenate-cache-output-bits words)
                  (s260-bit-plane-word words)))
  :hints (("Goal" :induct (s260-bit-plane-word words)
           :in-theory (e/d (s260-concatenate-cache-output-bits s260-bit-plane-word
                            s260-pin-word bitp natp 4vec-concat 4vec-rsh 4vec-part-select
                            4vec-shift-core 4vec-zero-ext 4vec->upper 4vec->lower 2vec-p 2vec->val
                            4vec-p s260-append-one-bit)
                           (loghead logapp logext)))))

(defthmd s260-path-samples-are-an-environment-extraction
  (equal (pairlis$ (s260-path-keys paths) (s260-port-values paths env))
         (svex-env-extract (s260-path-keys paths) env))
  :hints (("Goal" :induct (s260-path-keys paths)
           :in-theory (enable s260-path-keys s260-port-values svex-env-extract
                              svex-env-fastlookup))))

(defund s260-cache-half-samples (bank half pre)
  (s260-port-values (s260-bank-plane-ports 16 (s260-kv-memory-unit bank) half '("DO")) pre))

(defthmd s260-cache-half-inputs-are-in-the-physical-word-multiplexer
  (implies (and (member-equal bank '(:kc :vc)) (bitp half))
           (subsetp-equal
            (svex-vars (s260-cache-read-word-for-half (s260-kv-memory-unit bank) half))
            (svarlist-fix
             (s260-path-keys (s260-cache-mux-inputs (s260-kv-memory-unit bank)
                                                   (s260-kv-half-select bank))))))
  :hints (("Goal" :cases ((eq bank :kc) (equal half 0))
           :in-theory (union-theories
             '(member-equal bitp s260-kv-memory-unit s260-kv-half-select
               (:e s260-cache-read-word-for-half) (:e s260-cache-mux-inputs)
               (:e s260-path-keys) (:e svarlist-fix) (:e svex-vars) (:e subsetp-equal))
             (theory 'minimal-theory)))))

(defthmd s260-cache-half-word-denotes-the-physical-plane-output-bits
  (implies (and (member-equal bank '(:kc :vc)) (bitp half))
           (equal (svex-eval (s260-cache-read-word-for-half (s260-kv-memory-unit bank) half)
                             (s260-cache-operand-environment bank pre))
                  (s260-concatenate-cache-output-bits (s260-cache-half-samples bank half pre))))
  :hints (("Goal" :use (s260-cache-half-inputs-are-in-the-physical-word-multiplexer
                        (:instance svex-eval-extract-var-superset
                         (x (s260-cache-read-word-for-half (s260-kv-memory-unit bank) half))
                         (vars (s260-path-keys (s260-cache-mux-inputs (s260-kv-memory-unit bank)
                                                                      (s260-kv-half-select bank))))
                         (env pre))
                        (:instance s260-cache-plane-expression-concatenates-the-low-bits-of-the-measured-outputs
                         (paths (s260-bank-plane-ports 16 (s260-kv-memory-unit bank) half '("DO")))
                         (env pre)))
           :in-theory (union-theories
            '(s260-cache-operand-environment s260-cache-read-word-for-half s260-cache-half-samples
              s260-path-samples-are-an-environment-extraction)
            (theory 'minimal-theory)))))

(defthmd stories260k-rtl-the-selected-cache-operand-equals-the-observed-plane-word
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (half (s260-core-pin (s260-kv-half-select bank) pre))
       (word (s260-bit-plane-word (s260-cache-half-samples bank half pre))))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half) (natp word))
             (equal (s260-core-pin (s260-kv-word-output bank) pre) word)))
  :hints (("Goal" :use (s260-the-binary-cache-selector-chooses-the-assembled-source-word
                        (:instance s260-cache-half-word-denotes-the-physical-plane-output-bits
                         (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
                         (half (s260-core-pin (s260-kv-half-select bank)
                                  (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
           :in-theory (union-theories
            '(s260-a-known-physical-cache-word-is-the-observers-bit-plane-word)
            (theory 'minimal-theory)))))

(defund s260-cache-memory-contacts ()
  (s260-all-bank-ports '("ram_MEM")))

(defthmd s260-cache-memory-registers-carry-to-the-next-low-sample
  (and (s260-high-regs-preserved-p (s260-cache-memory-contacts)
                                  (s260-instrumented-ports) (car (s260-machine)))
       (s260-low-regs-ignore-rx-p (s260-cache-memory-contacts) (s260-instrumented-ports)))
  :hints (("Goal" :in-theory (union-theories
             '((:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p)
               (:e s260-cache-memory-contacts) (:e s260-instrumented-ports)
               (:e s260-machine) (:e car))
             (theory 'minimal-theory)))))

(defthmd stories260k-rtl-cache-memory-and-operand-register-samples-carry-across-the-clock
  (b* (((mv next & post) (s260-instrumented-rise prior pins fixed))
       (pre (mv-nth 1 (s260-instrumented-rise next (list 1 rx) fixed))))
    (and (equal (s260-port-values (s260-cache-memory-contacts) pre)
                (s260-port-values (s260-cache-memory-contacts) post))
         (equal (s260-port-values (s260-cache-issue-carried-contacts) pre)
                (s260-port-values (s260-cache-issue-carried-contacts) post))))
  :hints (("Goal" :use
            (s260-cache-memory-registers-carry-to-the-next-low-sample
             s260-cache-output-and-select-registers-carry-to-the-next-low-sample
             (:instance s260-register-carry-denotes
              (paths (s260-cache-memory-contacts))
              (table (s260-instrumented-ports)) (next (car (s260-machine)))
              (before (svex-alist-eval (car (s260-machine))
                                      (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))
              (rst (car pins)) (rx (cadr pins)))
             (:instance s260-register-carry-denotes
              (paths (s260-cache-issue-carried-contacts))
              (table (s260-instrumented-ports)) (next (car (s260-machine)))
              (before (svex-alist-eval (car (s260-machine))
                                      (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))
              (rst (car pins)) (rx (cadr pins)))
             (:instance s260-registers-ignore-serial-denotes
              (paths (s260-cache-memory-contacts)) (table (s260-instrumented-ports))
              (before (svex-alist-eval (car (s260-machine))
                       (s260-driving-env (svex-alist-eval (car (s260-machine))
                                          (s260-driving-env prior 0 (car pins) (cadr pins) fixed))
                                         1 (car pins) (cadr pins) fixed))))
             (:instance s260-registers-ignore-serial-denotes
              (paths (s260-cache-issue-carried-contacts)) (table (s260-instrumented-ports))
              (before (svex-alist-eval (car (s260-machine))
                       (s260-driving-env (svex-alist-eval (car (s260-machine))
                                          (s260-driving-env prior 0 (car pins) (cadr pins) fixed))
                                         1 (car pins) (cadr pins) fixed)))))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))
