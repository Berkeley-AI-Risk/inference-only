(in-package "SV")

(include-book "source-cache-operand-assembly" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-gate-edges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Resolve the read selector and each bit-plane enable at the two samples
; of the actual instrumented service edge.

(defund s260-cache-read-address-pin (bank)
  (s260-kv-field (s260-kv-memory-unit bank) nil))

(defund s260-cache-read-enable-pin (bank)
  (if (eq bank :kc) "kc_re" "vc_re"))

(defthmd s260-instrumented-cache-selector-step-is-checked
  (implies (member-equal bank '(:kc :vc))
    (s260-projected-successor-okp (list (cons "core" (s260-kv-half-select bank)))
      (s260-cache-selection-inputs (s260-kv-half-select bank)
        (s260-cache-read-address-pin bank) (s260-cache-read-enable-pin bank))
      '("select" "addr" "enable") (s260-cache-selection-expression)
      (s260-instrumented-ports) (car (s260-machine))))
  :hints (("Goal" :cases ((eq bank :kc))
           :in-theory (union-theories
             '(member-equal eq s260-kv-half-select s260-cache-read-enable-pin s260-cache-read-address-pin
               s260-kv-field s260-kv-memory-unit (:e s260-cache-selection-inputs)
               (:e s260-cache-selection-expression) (:e s260-projected-successor-okp)
               (:e s260-instrumented-ports) (:e s260-machine) (:e car) (:e equal) (:e cons))
             (theory 'minimal-theory)))))

(defthmd s260-cache-half-choice-denotes-on-binary-enable
  (implies (and (bitp enable) (4vec-p old) (4vec-p addr))
           (equal (svexlist-eval (s260-cache-selection-expression)
                     (pairlis$ '("select" "addr" "enable") (list old addr enable)))
                  (list (if (equal enable 1) (4vec-part-select 14 1 addr) old))))
  :hints (("Goal" :cases ((equal enable 1))
           :in-theory (e/d (bitp s260-cache-selection-expression svexlist-eval svex-apply
                            svex-eval-of-svex-call s260-string-wire-denotes pairlis$
                            svex-env-lookup s260-choice-constant)
                           (4vec-part-select 4vec-?* svex-eval)))))

(defthmd stories260k-rtl-the-cache-selector-captures-the-fetch-half-and-holds-without-a-fetch
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed))
       (select (s260-kv-half-select bank))
       (enable (s260-core-pin (s260-cache-read-enable-pin bank) pre))
       (addr (s260-core-pin (s260-cache-read-address-pin bank) pre)))
    (implies (and (member-equal bank '(:kc :vc)) (4vec-p (car pins)) (4vec-p (cadr pins))
                  (bitp enable))
             (equal (s260-core-pin select post)
                    (if (equal enable 1) (4vec-part-select 14 1 addr)
                      (s260-core-pin select pre)))))
  :hints (("Goal" :cases ((eq bank :kc))
           :use (s260-instrumented-cache-selector-step-is-checked
                 (:instance s260-instrumented-register-ports
                  (outputs (list (cons "core" (s260-kv-half-select bank))))
                  (inputs (s260-cache-selection-inputs (s260-kv-half-select bank)
                            (s260-cache-read-address-pin bank) (s260-cache-read-enable-pin bank)))
                  (locals '("select" "addr" "enable")) (exprs (s260-cache-selection-expression))))
           :in-theory (union-theories
             '(s260-instrumented-rise s260-cache-read-address-pin s260-cache-read-enable-pin
               s260-kv-field s260-kv-memory-unit s260-kv-half-select s260-one-port-value
               s260-cache-selection-inputs s260-child-paths s260-port-values s260-core-pin s260-pin
               s260-cache-half-choice-denotes-on-binary-enable 4vec-p-of-svex-env-lookup
               member-equal eq endp atom mv-nth (:e zp) (:e equal) (:e binary-+)
               (:e stringp) (:e append) binary-append car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defund s260-cache-write-enable-pin (unit)
  (if (equal unit "kc_mem_bank") "kc_we" "vc_we"))

(defund s260-cache-plane-gate-inputs (prefix)
  (b* ((unit (cadr prefix)) (keyp (equal unit "kc_mem_bank")))
    (s260-child-paths '("core")
      (list (s260-cache-write-enable-pin unit) (s260-kv-field unit t)
            (s260-cache-read-enable-pin (if keyp :kc :vc)) (s260-kv-field unit nil)))))

(defund s260-cache-plane-gate-expressions (prefix)
  (let ((half (caddr prefix)))
    (list (s260-kv-enable-expression "we" "wa" half)
          (s260-kv-enable-expression "re" "ra" half))))

(defund s260-cache-plane-gate-checked-p (prefix)
  (s260-projected-circuit-okp (s260-child-paths prefix '("CEA" "CEB"))
    (s260-cache-plane-gate-inputs prefix) '("we" "wa" "re" "ra")
    (s260-cache-plane-gate-expressions prefix) (s260-instrumented-ports) '(("clk" . 0))))

(defun s260-cache-plane-gates-checked-p (prefixes)
  (if (atom prefixes) t
    (and (s260-cache-plane-gate-checked-p (car prefixes))
         (s260-cache-plane-gates-checked-p (cdr prefixes)))))

(defthmd s260-all-cache-plane-gates-are-checked
  (s260-cache-plane-gates-checked-p (s260-cache-planes))
  :hints (("Goal" :in-theory (union-theories
            '((:e s260-cache-plane-gates-checked-p) (:e s260-cache-planes))
            (theory 'minimal-theory)))))

(defthmd s260-cache-plane-gates-checked-member
  (implies (and (s260-cache-plane-gates-checked-p prefixes) (member-equal prefix prefixes))
           (s260-cache-plane-gate-checked-p prefix))
  :hints (("Goal" :induct (s260-cache-plane-gates-checked-p prefixes)
           :in-theory (union-theories '(s260-cache-plane-gates-checked-p member-equal atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-measured-cache-plane-gates-denote
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (implies (member-equal prefix (s260-cache-planes))
             (equal (s260-port-values (s260-child-paths prefix '("CEA" "CEB")) pre)
                    (svexlist-eval (s260-cache-plane-gate-expressions prefix)
                      (pairlis$ '("we" "wa" "re" "ra")
                                (s260-port-values (s260-cache-plane-gate-inputs prefix) pre))))))
  :hints (("Goal" :use (s260-all-cache-plane-gates-are-checked
             (:instance s260-cache-plane-gates-checked-member (prefixes (s260-cache-planes)))
             (:instance s260-instrumented-combinational-ports
              (outputs (s260-child-paths prefix '("CEA" "CEB")))
              (inputs (s260-cache-plane-gate-inputs prefix))
              (locals '("we" "wa" "re" "ra")) (exprs (s260-cache-plane-gate-expressions prefix))))
           :in-theory (union-theories '(s260-cache-plane-gate-checked-p) (theory 'minimal-theory)))))

(defthmd s260-an-enabled-cache-plane-has-the-addressed-half
  (b* ((gate (svex-env-lookup en-name env)) (addr (svex-env-lookup addr-name env)))
    (implies (and (stringp en-name) (stringp addr-name) (bitp gate) (bitp half)
                  (implies (equal gate 1) (integerp addr)))
             (equal (svex-eval (s260-kv-enable-expression en-name addr-name half) env)
                    (if (and (equal gate 1) (equal (4vec-part-select 14 1 addr) half)) 1 0))))
  :hints (("Goal" :cases ((equal gate 0) (equal half 0))
           :in-theory (e/d (s260-kv-enable-expression svexlist-eval svex-apply
                             svex-eval-of-svex-call s260-integer-quote-value
                             s260-cache-variable-evaluation s260-string-wire-denotes bitp 4vec-==
                             4vec-bitand 3vec-bitand 3vec-fix 2vec-p 2vec->val
                             4vec->upper 4vec->lower 4vec-part-select 4vec-rsh
                             4vec-shift-core 4vec-zero-ext 4vec-reduction-and 3vec-reduction-and
                             4vec-bitxor 3vec-bitxor 4vec-bitnot 3vec-bitnot)
                            (svex-eval loghead logtail)))))

(defund s260-half-qualified-cache-enable (gate addr half)
  (if (and (equal gate 1) (equal (4vec-part-select 14 1 addr) half)) 1 0))

(defthmd s260-cache-plane-gate-list-denotes-the-qualified-enables
  (implies (and (bitp half) (bitp we) (bitp re) (4vec-p wa) (4vec-p ra)
                (implies (equal we 1) (integerp wa))
                (implies (equal re 1) (integerp ra)))
           (equal (svexlist-eval (list (s260-kv-enable-expression "we" "wa" half)
                                       (s260-kv-enable-expression "re" "ra" half))
                     (pairlis$ '("we" "wa" "re" "ra") (list we wa re ra)))
                  (list (s260-half-qualified-cache-enable we wa half)
                        (s260-half-qualified-cache-enable re ra half))))
  :hints (("Goal" :use
             ((:instance s260-an-enabled-cache-plane-has-the-addressed-half
               (en-name "we") (addr-name "wa")
               (env (pairlis$ '("we" "wa" "re" "ra") (list we wa re ra))))
              (:instance s260-an-enabled-cache-plane-has-the-addressed-half
               (en-name "re") (addr-name "ra")
               (env (pairlis$ '("we" "wa" "re" "ra") (list we wa re ra)))))
           :in-theory (enable s260-half-qualified-cache-enable svexlist-eval
                              svex-env-lookup pairlis$ bitp 4vec-fix-of-4vec
                              4vec-p-when-integerp))))

(defthmd stories260k-rtl-each-cache-plane-is-enabled-only-for-its-bank-and-half
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (half (caddr prefix))
       ((list we wa re ra) (s260-port-values (s260-cache-plane-gate-inputs prefix) pre)))
    (implies (and (member-equal prefix (s260-cache-planes)) (bitp half) (bitp we) (bitp re)
                  (implies (equal we 1) (integerp wa))
                  (implies (equal re 1) (integerp ra)))
             (equal (s260-port-values (s260-child-paths prefix '("CEA" "CEB")) pre)
                    (list (s260-half-qualified-cache-enable we wa half)
                          (s260-half-qualified-cache-enable re ra half)))))
  :hints (("Goal" :use (s260-measured-cache-plane-gates-denote
            (:instance s260-cache-plane-gate-list-denotes-the-qualified-enables
             (half (caddr prefix))
             (we (car (s260-port-values (s260-cache-plane-gate-inputs prefix)
                        (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
             (wa (cadr (s260-port-values (s260-cache-plane-gate-inputs prefix)
                         (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
             (re (caddr (s260-port-values (s260-cache-plane-gate-inputs prefix)
                          (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
             (ra (cadddr (s260-port-values (s260-cache-plane-gate-inputs prefix)
                           (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))))
           :in-theory (union-theories
              '(s260-cache-plane-gate-inputs s260-cache-plane-gate-expressions s260-child-paths
                s260-port-values 4vec-p-of-svex-env-lookup pairlis$ endp atom car-cons cdr-cons
                binary-append (:e binary-append) (:e consp) (:e atom))
              (theory 'minimal-theory)))))
