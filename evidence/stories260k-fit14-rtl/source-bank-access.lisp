(in-package "SV")
(include-book "source-register-carry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "accesses/accesses" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s260-access-bank-names (banks)
  (if (endp banks) nil
    (cons (cadar banks) (if (caddar banks) (cons (caddar banks) (s260-access-bank-names (cdr banks)))
                          (s260-access-bank-names (cdr banks))))))
(defund s260-access-names ()
  (append (s260-access-bank-names *s14-model-banks*)
          (list "weight_read" "rotary_read" "tape_read" (make-svar :name '("exponential" . "request_valid_i")))))
(defund s260-access-outputs () (s260-core-port-paths (s260-access-names)))
(defconst *s260-access-locals* '("pc" "age" "live" "store"))
(defund s260-access-input-paths () (s260-child-paths '("core") *s260-access-locals*))
(defund s260-access-expressions () (s260-source-control-expressions (s260-access-names) (s14-settle '(("op" 4)) nil)))
(defthmd s260-source-bank-requests-checked
  (s260-projected-circuit-okp (s260-access-outputs) (s260-access-input-paths) *s260-access-locals*
      (s260-access-expressions) (cadr (s260-machine)) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-access-outputs)
                      (:e s260-access-input-paths) (:e s260-access-expressions) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
; The released model reserves two slots per bank. Scalar registers have
; no array write enable. Keep every actual strobe and the last four ROM/tape requests.
(defun s260-real-bank-flags (banks flags)
  (if (endp banks) flags
    (cons (car flags) (if (caddar banks) (cons (cadr flags) (s260-real-bank-flags (cdr banks) (cddr flags)))
                        (s260-real-bank-flags (cdr banks) (cddr flags))))))
(defund s260-released-access-rows () *s14-access-exprs*)
(defund s260-access-row (pc)
  (s260-release-agrees (s260-specialize-expressions (s260-access-expressions) (list (cons "pc" pc)))
                       (s260-real-bank-flags *s14-model-banks* (nth pc (s260-released-access-rows)))))
(defun s260-check-access-rows (n)
  (if (zp n) t (and (s260-access-row (1- n)) (s260-check-access-rows (1- n)))))
(defthmd s260-checked-all-access-rows
  (s260-check-access-rows 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-check-access-rows)) (theory 'minimal-theory)))))

(defthmd s260-filtered-strobes-evaluate
  (implies (<= (* 2 (len banks)) (len flags))
           (equal (svexlist-eval (s260-real-bank-flags banks flags) env)
                  (s260-real-bank-flags banks (svexlist-eval flags env))))
  :hints (("Goal" :induct (s260-real-bank-flags banks flags)
           :expand ((len flags) (len (cdr flags)) (svexlist-eval flags env) (svexlist-eval (cdr flags) env))
           :in-theory (enable s260-real-bank-flags))))
(defun s260-even-access-rows-p (rows banks)
  (if (endp rows) t (and (<= (* 2 (len banks)) (len (car rows)))
                          (s260-even-access-rows-p (cdr rows) banks))))
(defthmd s260-access-table-width
  (and (equal (len (s260-released-access-rows)) 104)
       (s260-even-access-rows-p (s260-released-access-rows) *s14-model-banks*))
  :hints (("Goal" :in-theory (union-theories '((:e len) (:e s260-released-access-rows) (:e s260-even-access-rows-p))
                                   (theory 'minimal-theory)))))
(defthmd s260-width-of-selected-access-row
  (implies (and (natp pc) (< pc (len rows)) (s260-even-access-rows-p rows banks))
           (<= (* 2 (len banks)) (len (nth pc rows))))
  :hints (("Goal" :induct (nth pc rows) :in-theory (enable nth))))
(defthmd s260-selected-access-row
  (implies (and (s260-check-access-rows n) (natp pc) (< pc (nfix n))) (s260-access-row pc))
  :hints (("Goal" :induct (s260-check-access-rows n) :in-theory (disable s260-access-row))))
(defthmd s260-row-ignores-pc-after-selection
  (implies (subsetp-equal (svexlist-vars row) '("age" "live" "store"))
    (equal (svexlist-eval row (list (cons "pc" pc) (cons "age" age) (cons "live" live) (cons "store" store)))
           (svexlist-eval row (list (cons "age" age) (cons "live" live) (cons "store" store)))))
  :hints (("Goal" :use ((:instance svexlist-eval-extract-var-superset (x row) (vars '("age" "live" "store"))
                  (env (list (cons "pc" pc) (cons "age" age) (cons "live" live) (cons "store" store))))
                (:instance svexlist-eval-extract-var-superset (x row) (vars '("age" "live" "store"))
                  (env (list (cons "age" age) (cons "live" live) (cons "store" store)))))
           :in-theory (enable svex-env-extract svex-env-fastlookup svex-env-lookup))))
(defthmd s260-access-table-free
  (s14-access-free-vars-ok (s260-released-access-rows))
  :hints (("Goal" :in-theory (union-theories '((:e s14-access-free-vars-ok) (:e s260-released-access-rows)) (theory 'minimal-theory)))))
(defthmd s260-access-row-free
  (implies (s14-access-free-vars-ok rows) (subsetp-equal (svexlist-vars (nth pc rows)) '("age" "live" "store")))
  :hints (("Goal" :induct (nth pc rows) :in-theory (enable nth s14-access-free-vars-ok))))
(defund s260-access-evaluation-env (pc age live store)
  (list (cons "pc" pc) (cons "age" age) (cons "live" live) (cons "store" store)))
(defthmd s260-access-env-pc-agrees
  (implies (natp pc) (s260-binding-agrees-p (list (cons "pc" pc)) (s260-access-evaluation-env pc age live store)))
  :hints (("Goal" :in-theory (enable s260-access-evaluation-env s260-binding-agrees-p svex-env-lookup 4vec-fix))))
(defthmd s260-access-operating-row
  (implies (and (natp pc) (< pc 104))
    (equal (svexlist-eval (s260-access-expressions) (s260-access-evaluation-env pc age live store))
           (s260-real-bank-flags *s14-model-banks* (s14-recorded-flags pc age live store))))
  :hints (("Goal" :use (s260-checked-all-access-rows (:instance s260-selected-access-row (n 104))
                s260-access-table-width s260-access-table-free s260-access-env-pc-agrees
                (:instance s260-width-of-selected-access-row (rows (s260-released-access-rows)) (banks *s14-model-banks*))
                (:instance s260-access-row-free (rows (s260-released-access-rows)))
                (:instance s260-identical-register-words-denote (env (s260-access-evaluation-env pc age live store))
                    (xs (s260-specialize-expressions (s260-access-expressions) (list (cons "pc" pc))))
                    (ys (s260-real-bank-flags *s14-model-banks* (nth pc (s260-released-access-rows)))))
                (:instance s260-row-ignores-pc-after-selection (row (nth pc (s260-released-access-rows)))))
           :in-theory (union-theories '(s260-access-evaluation-env s260-access-row s260-specialized-expressions-denote
                 s260-filtered-strobes-evaluate s14-recorded-flags s260-released-access-rows return-last (:e nfix))
                                     (theory 'minimal-theory)))))

(defund s260-access-code (pc age live store) (logapp 1 store (logapp 1 live (logapp 7 age pc))))
(defthmd s260-access-code-fields
  (implies (and (natp pc) (unsigned-byte-p 7 age) (bitp live) (bitp store))
    (let ((code (s260-access-code pc age live store)))
      (and (equal (logtail 9 code) pc) (equal (loghead 7 (logtail 2 code)) age)
           (equal (logbit 1 code) live) (equal (logcar code) store))))
  :hints (("Goal" :in-theory (enable s260-access-code bitops::logtail-of-logapp-split bitp logbit))))
(defthmd s260-access-code-in-range
  (implies (and (natp pc) (< pc 104) (unsigned-byte-p 7 age) (bitp live) (bitp store))
    (and (natp (s260-access-code pc age live store)) (< (s260-access-code pc age live store) (* 104 512))))
  :hints (("Goal" :in-theory (enable s260-access-code logapp bitp unsigned-byte-p))))
(defthmd s260-reference-access-result
  (implies (and (natp pc) (< pc 104) (unsigned-byte-p 7 age) (bitp live) (bitp store))
    (equal (s14-recorded-flags pc age live store) (s14-contract-flags pc age live store)))
  :hints (("Goal" :use (s260-access-code-fields s260-access-code-in-range
                   (:instance s14-all-valid-core-bank-enables (code (s260-access-code pc age live store))))
          :in-theory (union-theories '(s14-address-independent-enables) (theory 'minimal-theory)))))
(defthmd s260-read-access-inputs
  (equal (s260-port-values (s260-access-input-paths) pre)
         (list (svex-env-lookup (make-svar :name '("core" . "pc")) pre)
               (svex-env-lookup (make-svar :name '("core" . "age")) pre)
               (svex-env-lookup (make-svar :name '("core" . "live")) pre)
               (svex-env-lookup (make-svar :name '("core" . "store")) pre)))
  :hints (("Goal" :in-theory (enable s260-access-input-paths s260-port-values))))
(defthm stories260k-rtl-read-and-write-strobes-follow-the-decoded-instruction-on-all-104-sites
  (let* ((pre (mv-nth 1 (s260-service-rise prior pins fixed))) (values (s260-port-values (s260-access-input-paths) pre))
         (pc (car values)) (age (cadr values)) (live (caddr values)) (store (cadddr values)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (natp pc) (< pc 104) (unsigned-byte-p 7 age) (bitp live) (bitp store))
      (equal (s260-port-values (s260-access-outputs) pre)
             (s260-real-bank-flags *s14-model-banks* (s14-contract-flags pc age live store)))))
  :hints (("Goal" :use (s260-source-bank-requests-checked
               (:instance s260-clocked-combinational-ports (outputs (s260-access-outputs)) (inputs (s260-access-input-paths))
                          (locals *s260-access-locals*) (exprs (s260-access-expressions)))
               (:instance s260-access-operating-row
                 (pc (svex-env-lookup (make-svar :name '("core" . "pc")) (mv-nth 1 (s260-service-rise prior pins fixed))))
                 (age (svex-env-lookup (make-svar :name '("core" . "age")) (mv-nth 1 (s260-service-rise prior pins fixed))))
                 (live (svex-env-lookup (make-svar :name '("core" . "live")) (mv-nth 1 (s260-service-rise prior pins fixed))))
                 (store (svex-env-lookup (make-svar :name '("core" . "store")) (mv-nth 1 (s260-service-rise prior pins fixed))))))
           :in-theory (union-theories '(s260-reference-access-result s260-read-access-inputs s260-access-evaluation-env
                       pairlis$ car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e atom)) (theory 'minimal-theory))))
  :rule-classes nil)
