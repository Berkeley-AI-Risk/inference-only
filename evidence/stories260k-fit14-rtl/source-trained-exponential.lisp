(in-package "SV")

(include-book "source-exponential-port" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s260-exp-abstract-forms () (s260-exp-factor (s260-exp-edge-forms) (s260-exp-read-in (s260-exp-edge-forms))))
(defund s260-exp-word-form () (s260-exp-read-in (s260-exp-edge-forms)))
(defthmd s260-exp-cut-is-actual-lookup
  (and (equal (s260-exp-word-form) '(partsel (* 32 (b- 4095 (partsel 0 12 "index_i"))) 32 (concat 131072 "value_mem" (-1 . 0))))
       (equal (svexlist-compose (s260-exp-abstract-forms) (list (cons "trained-read-word" (s260-exp-word-form)))) (s260-exp-edge-forms)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-exp-word-form) (:e s260-exp-edge-forms)
              (:e s260-exp-abstract-forms) (:e svexlist-compose) (:e cons)) (theory 'minimal-theory)))))
(defund s260-exp-enabled-env (idx image endpoint oldend valid index-fault sticky low)
  (pairlis$ *s260-exp-names* (list 1 idx 1 0 image endpoint oldend valid index-fault sticky low)))
(defund s260-exp-response (outs) (list (nth 2 outs) (nth 3 outs) (nth 4 outs)))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s260-exp-encoded-word-p (w) (and (unsigned-byte-p 31 w) (< 0 w) (<= w 1073741824)))
(fgl::def-fgl-thm s260-exp-interior-response
  (implies (and (unsigned-byte-p 12 idx) (s260-exp-encoded-word-p word))
    (equal (s260-exp-response (svexlist-eval (s260-exp-abstract-forms)
             (acons "trained-read-word" word (s260-exp-enabled-env idx image endpoint oldend valid index-fault sticky low))))
           (list 1 word 0)))
  :rule-classes nil)
(fgl::def-fgl-thm s260-exp-endpoint-response
  (implies (and (s260-exp-encoded-word-p endpoint))
    (equal (s260-exp-response (svexlist-eval (s260-exp-abstract-forms)
             (acons "trained-read-word" word (s260-exp-enabled-env 4096 image endpoint oldend valid index-fault sticky low))))
           (list 1 endpoint 0)))
  :rule-classes nil)
(defthmd s260-exp-enabled-response
  (b* ((env (s260-exp-enabled-env idx image endpoint oldend valid index-fault sticky low))
       (selected (if (equal idx 4096) endpoint (svex-eval (s260-exp-word-form) env))))
    (implies (and (unsigned-byte-p 13 idx) (<= idx 4096) (s260-exp-encoded-word-p selected))
        (equal (s260-exp-response (svexlist-eval (s260-exp-edge-forms) env)) (list 1 selected 0))))
  :hints (("Goal" :cases ((equal idx 4096)) :use (s260-exp-cut-is-actual-lookup
                (:instance s260-exp-endpoint-response (word (svex-eval (s260-exp-word-form) (s260-exp-enabled-env idx image endpoint oldend valid index-fault sticky low))))
                (:instance s260-exp-interior-response
                  (word (svex-eval (s260-exp-word-form) (s260-exp-enabled-env idx image endpoint oldend valid index-fault sticky low))))
                (:instance s260-single-cut-eval (xs (s260-exp-abstract-forms)) (cut (s260-exp-word-form))
                    (env (s260-exp-enabled-env idx image endpoint oldend valid index-fault sticky low))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)))))

(defthmd s260-exp-address-in-range
  (implies (unsigned-byte-p 12 idx)
    (and (equal (4vec-part-select 0 12 idx) idx)
         (equal (4vec-times 32 (4vec-minus 4095 idx)) (* 32 (- 4095 idx)))))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core 4vec-minus 4vec-times 4vec-p-when-integerp
                   4vec->upper 4vec->lower 2vec-p 2vec->val 4vec))))
(defthmd s260-exp-symbolic-read
  (implies (and (natp idx) (< idx 4096) (integerp image))
    (equal (svex-eval (s260-exp-word-form) (s260-exp-enabled-env idx image endpoint oldend valid index-fault sticky low))
           (s260-memory-word 32 4096 idx image)))
  :hints (("Goal" :use (s260-exp-cut-is-actual-lookup
             (:instance s260-read-under-high-extension (offset (* 32 (- 4095 idx))) (bits 131072) (width 32) (mem image)
               (high (4vec-x))))
        :in-theory (e/d (s260-exp-enabled-env s260-memory-word s260-exp-address-in-range svex-eval svexlist-eval
                         svex-apply svex-env-lookup pairlis$ unsigned-byte-p integer-range-p natp)
                        (4vec-times 4vec-minus 4vec-part-select 4vec-concat s260-exp-edge-forms s260-exp-word-form
                         (:e s260-exp-edge-forms) (:e s260-exp-abstract-forms) svexlist-compose)))))
(defun s260-exp-image-encoded-p (words)
  (if (endp words) t (and (s260-exp-encoded-word-p (car words)) (s260-exp-image-encoded-p (cdr words)))))
(defthmd s260-exp-encoded-at
  (implies (and (natp idx) (< idx (len words)) (s260-exp-image-encoded-p words))
           (s260-exp-encoded-word-p (nth idx words)))
  :hints (("Goal" :induct (nth idx words) :in-theory (enable s260-exp-image-encoded-p))))
(defthmd s260-all-model-exp-words-encoded
  (and (s260-exp-image-encoded-p (s260-trained-rom-words :exp)) (equal (len (s260-trained-rom-words :exp)) 4097))
  :hints (("Goal" :in-theory (union-theories '((:e len) (:e s260-trained-rom-words) (:e s260-exp-image-encoded-p))
                                (theory 'minimal-theory)))))
(defthmd s260-exp-selected-trained-word
  (let* ((image (s260-pin '("core" "exponential" . "value_mem") (s260-source-configuration)))
         (endpoint (s260-pin '("core" "exponential" . "endpoint_value") (s260-source-configuration)))
         (word (nth idx (s260-trained-rom-words :exp))))
    (implies (and (natp idx) (<= idx 4096))
       (and (s260-exp-encoded-word-p word)
            (equal (if (equal idx 4096) endpoint
                      (svex-eval (s260-exp-word-form) (s260-exp-enabled-env idx image endpoint oldend valid index-fault sticky low)))
                    word))))
  :hints (("Goal" :cases ((equal idx 4096))
            :use (s260-all-model-exp-words-encoded (:instance s260-exp-encoded-at (words (s260-trained-rom-words :exp)))
                 s260-configured-image-probes (:instance s260-rotary-and-exponential-logical-addresses (i idx))
                 (:instance s260-numeric-image-word (w 32) (n 4096) (i idx) (m (s260-rom-bit-image :exp)))
                 (:instance s260-exp-symbolic-read (image (s260-rom-bit-image :exp))
                    (endpoint (s260-pin '("core" "exponential" . "endpoint_value") (s260-source-configuration)))))
          :in-theory (union-theories '(s260-exp-encoded-word-p (:type-prescription s260-rom-bit-image) bitops::loghead-identity
                    unsigned-byte-p integer-range-p natp (:e posp) (:e expt)) (theory 'minimal-theory)))))

(defthmd s260-enabled-exp-equations-return-the-trained-value
  (let* ((image (s260-pin '("core" "exponential" . "value_mem") (s260-source-configuration)))
         (endpoint (s260-pin '("core" "exponential" . "endpoint_value") (s260-source-configuration)))
         (env (s260-exp-enabled-env idx image endpoint oldend valid index-fault sticky low)))
    (implies (and (natp idx) (<= idx 4096))
       (equal (s260-exp-response (svexlist-eval (s260-exp-edge-forms) env))
              (list 1 (nth idx (s260-trained-rom-words :exp)) 0))))
  :hints (("Goal" :use (s260-exp-selected-trained-word
                 (:instance s260-exp-enabled-response (image (s260-pin '("core" "exponential" . "value_mem") (s260-source-configuration)))
                            (endpoint (s260-pin '("core" "exponential" . "endpoint_value") (s260-source-configuration)))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt)) (theory 'minimal-theory)))))
(defthmd s260-sampled-exp-input-env
  (implies (and (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 1) (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1) (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0))
    (equal (pairlis$ *s260-exp-names* (s260-rom-values (s260-exp-paths *s260-exp-names*) pre fixed))
           (s260-exp-enabled-env (s260-pin '("core" "exponential" . "index_i") pre) (s260-pin '("core" "exponential" . "value_mem") fixed) (s260-pin '("core" "exponential" . "endpoint_value") fixed)
             (s260-pin '("core" "exponential" . "endpoint_select_q") pre) (s260-pin '("core" "exponential" . "response_valid_q") pre) (s260-pin '("core" "exponential" . "response_index_fault_q") pre) (s260-pin '("core" "exponential" . "range_fault_o") pre) (s260-pin '("core" "exponential" . "low_data_q") pre))))
  :hints (("Goal" :in-theory (union-theories '(s260-rom-values s260-exp-enabled-env (:e s260-exp-paths)
                     (:e member-equal) (:e endp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-sampled-exp-result-pins
  (equal (s260-exp-response (s260-port-values (s260-exp-paths *s260-exp-results*) post))
         (list (s260-pin '("core" "exponential" . "response_valid_o") post) (s260-pin '("core" "exponential" . "value_o") post) (s260-pin '("core" "exponential" . "response_fault_o") post)))
  :hints (("Goal" :in-theory (union-theories '(s260-exp-response s260-port-values s260-pin nth (:e zp) car-cons cdr-cons
             (:e binary-+) (:e s260-exp-paths) (:e endp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-exponential-port-returns-the-trained-entry-at-every-legal-index
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration)))
       (idx (s260-pin '("core" "exponential" . "index_i") pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins))
                  (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1) (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0)
                  (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 1) (natp idx) (<= idx 4096))
        (equal (list (s260-pin '("core" "exponential" . "response_valid_o") post) (s260-pin '("core" "exponential" . "value_o") post) (s260-pin '("core" "exponential" . "response_fault_o") post))
               (list 1 (nth idx (s260-trained-rom-words :exp)) 0))))
  :hints (("Goal" :use ((:instance s260-source-exp-edge (fixed (s260-source-configuration)))
             (:instance s260-enabled-exp-equations-return-the-trained-value
               (idx (s260-pin '("core" "exponential" . "index_i") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))) (oldend (s260-pin '("core" "exponential" . "endpoint_select_q") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
               (valid (s260-pin '("core" "exponential" . "response_valid_q") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
               (index-fault (s260-pin '("core" "exponential" . "response_index_fault_q") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
               (sticky (s260-pin '("core" "exponential" . "range_fault_o") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
               (low (s260-pin '("core" "exponential" . "low_data_q") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
             (:instance s260-sampled-exp-result-pins (post (mv-nth 2 (s260-instrumented-rise prior pins (s260-source-configuration))))))
          :in-theory (union-theories '(s260-sampled-exp-input-env) (theory 'minimal-theory))))
  :rule-classes nil)
