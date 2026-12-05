; Authenticate the attention and SwiGLU exponential ROM against all 4097 model entries.
(in-package "SV")
(include-book "fitted-trained-row-memory-reads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-fe-path (bank name) (list* "core" "exponential" (concatenate 'string "value_mem_value_mem_0_" (str::natstr bank) "_s") name))
(defun ts-fe-raw (bank next) (ts-add-reg (ts-fe-path bank "bp_reg_sync") next))
(defun ts-fe-image (bank) (svex-env-lookup (make-svar :name (ts-fe-path bank "ram_MEM")) (caddr (ts-machine-tables))))
(defun ts-fe-first (bank) (ts-head-activation-argument 1 (ts-head-activation-argument 1 (ts-head-activation-argument 1 (ts-fe-raw bank t)))))
(defun ts-fe-ce (bank) (ts-head-activation-argument 0 (ts-fe-first bank)))
(defun ts-fe-base (bank) (ts-head-activation-argument 0 (ts-head-activation-argument 1 (ts-fe-first bank))))
(defun ts-fe-old (bank) (svex-var (s14-public-register-key (ts-fe-path bank "bp_reg_sync"))))
(defun ts-fe-quoted (bank) (svex-quote (4vec-concat 16384 (ts-fe-image bank) (4vec-x))))
(defun ts-fe-payload (bank) (ts-probability-payload-bits 4 0 (ts-fe-base bank) (ts-fe-ce bank) 0 (ts-fe-quoted bank) (ts-fe-old bank)))
(defun ts-fe-expected (bank) (svex-call 'concat (list 32 (svex-call 'concat (list 4 (ts-fe-payload bank)
    (svex-call 'rsh (list 4 (ts-fe-old bank))))) 0)))

(defthmd ts-fe-the-eight-core-rom-banks-share-controls-and-the-authenticated-images
 (implies (unsigned-byte-p 3 bank)
   (and (equal (svex-eval (ts-fe-raw bank t) env) (svex-eval (ts-fe-expected bank) env))
        (equal (ts-fe-base bank) (ts-fe-base 0)) (equal (ts-fe-ce bank) (ts-fe-ce 0))
        (equal (ts-fe-image bank) (ts-probability-image bank))))
 :hints (("Goal" :use (ts-probability-bank-index-is-in-inventory
        (:instance svex-rewrite-top-correct (x (ts-fe-raw bank t)))
        (:instance svex-rewrite-top-correct (x (ts-fe-expected bank))))
   :in-theory (union-theories '(member-equal car-cons cdr-cons (:e member-equal) (:e equal) (:e car) (:e cdr) (:e consp)
         (:e ts-fe-base) (:e ts-fe-ce) (:e ts-fe-image) (:e ts-probability-image) (:e ts-fe-expected) (:e ts-fe-raw)
         (:e svex-rewrite-top)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fe-low-is-the-read-payload
 (equal (4vec-part-select 0 4 (svex-eval (ts-fe-expected bank) env)) (4vec-zero-ext 4 (svex-eval (ts-fe-payload bank) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-fe-expected ts-row-eval-constant-width-concat ts-row-eval-of-integer
       ts-probability-first-nibble-is-independent-of-upper-register (:e natp) (:e integerp)) (theory 'minimal-theory))))))
(defthmd ts-fe-the-enabled-core-bank-captures-its-trained-nibble
 (implies (and (unsigned-byte-p 3 bank) (unsigned-byte-p 12 index) (equal (svex-eval (ts-fe-ce 0) env) 1)
              (equal (svex-eval (ts-fe-base 0) env) (* 4 index)))
    (equal (4vec-part-select 0 4 (svex-eval (ts-fe-raw bank t) env))
           (loghead 4 (logtail (* 4 index) (nth bank *ts-probability-images*)))))
 :hints (("Goal" :use (ts-fe-the-eight-core-rom-banks-share-controls-and-the-authenticated-images ts-fe-low-is-the-read-payload
        ts-probability-aligned-address-and-lookup-stay-in-range ts-probability-image-selects-the-fitted-bank
        (:instance ts-probability-memory-bit-slice-is-the-immutable-nibble (vector (ts-fe-image bank)))
        (:instance ts-probability-payload-uses-the-read-lanes-unless-reset (n 4) (bit 0) (base (ts-fe-base bank)) (ce (ts-fe-ce bank))
             (reset 0) (image (ts-fe-quoted bank)) (old (ts-fe-old bank)))
        (:instance ts-row-read-lanes-form-selected-slice (n 4) (bit 0) (base (ts-fe-base bank)) (en (ts-fe-ce bank))
             (raw (ts-fe-quoted bank)) (q (ts-fe-old bank))))
   :in-theory (union-theories '(ts-fe-payload ts-fe-quoted ts-probability-quoted-image-evaluates-to-the-numerical-vector
      ts-row-eval-of-integer (:e 4vec-zero-ext) (:e bitp) (:e equal) (:e natp) (:e integerp)
      (:e binary-+) (:e unary--) (:e binary-*) commutativity-of-+ unicity-of-0 fix-of-number
      (:compound-recognizer acl2::natp-compound-recognizer)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fe-bank-width
 (and (equal (4vec-concat 4 raw 0) (4vec-part-select 0 4 raw))
      (equal (4vec-concat 3 raw 0) (4vec-concat 3 (4vec-part-select 0 4 raw) 0)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core 2vec-p 2vec->val)))))
(defun ts-fe-chunk (bank) (ts-launch-word (if (equal bank 7) 3 4) (ts-fe-path bank "bp_reg_sync") t))
(local (defthmd ts-fe-chunk-uses-the-low-nibble
 (let ((nibble (4vec-part-select 0 4 (svex-eval (ts-fe-raw bank t) env))))
  (equal (svex-eval (ts-fe-chunk bank) env) (if (equal bank 7) (4vec-concat 3 nibble 0) nibble)))
 :hints (("Goal" :cases ((equal bank 7)) :use ((:instance ts-fe-bank-width (raw (svex-eval (ts-fe-raw bank t) env))))
  :in-theory (union-theories '(ts-fe-chunk ts-launch-word ts-fe-raw ts-add-reg s14-public-limit-term ts-row-eval-constant-width-concat
     ts-row-eval-of-integer (:e natp) (:e integerp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fe-joined (n bank)
 (if (zp n) 0 (if (equal n 1) (ts-fe-chunk bank)
   (svex-call 'concat (list 4 (ts-fe-chunk bank) (ts-fe-joined (1- n) (1+ (nfix bank))))))))
(local (defthmd ts-fe-joined-is-the-actual-next-exponential-payload
 (equal (ts-fe-joined 8 0) (ts-exp-next-payload 0))
 :hints (("Goal" :in-theory (union-theories '((:e ts-fe-joined) (:e ts-exp-next-payload)) (theory 'minimal-theory))))))
(defthmd ts-fe-the-eight-captured-core-banks-return-the-trained-exponential
 (implies (and (unsigned-byte-p 12 index) (equal (svex-eval (ts-fe-ce 0) env) 1)
               (equal (svex-eval (ts-fe-base 0) env) (* 4 index)))
   (equal (svex-eval (ts-exp-next-payload 0) env) (nth index (exp-words))))
 :hints (("Goal" :use (ts-fe-joined-is-the-actual-next-exponential-payload
      (:instance ts-probability-packed-reference-is-the-table-or-zero (reset 0))
      (:instance ts-fe-the-enabled-core-bank-captures-its-trained-nibble (bank 0))
      (:instance ts-fe-the-enabled-core-bank-captures-its-trained-nibble (bank 1))
      (:instance ts-fe-the-enabled-core-bank-captures-its-trained-nibble (bank 2))
      (:instance ts-fe-the-enabled-core-bank-captures-its-trained-nibble (bank 3))
      (:instance ts-fe-the-enabled-core-bank-captures-its-trained-nibble (bank 4))
      (:instance ts-fe-the-enabled-core-bank-captures-its-trained-nibble (bank 5))
      (:instance ts-fe-the-enabled-core-bank-captures-its-trained-nibble (bank 6))
      (:instance ts-fe-the-enabled-core-bank-captures-its-trained-nibble (bank 7)))
   :expand ((ts-fe-joined 8 0) (ts-probability-pack-reference 8 0 index 0)
      (ts-fe-joined 7 1) (ts-probability-pack-reference 7 1 index 0)
      (ts-fe-joined 6 2) (ts-probability-pack-reference 6 2 index 0)
      (ts-fe-joined 5 3) (ts-probability-pack-reference 5 3 index 0)
      (ts-fe-joined 4 4) (ts-probability-pack-reference 4 4 index 0)
      (ts-fe-joined 3 5) (ts-probability-pack-reference 3 5 index 0)
      (ts-fe-joined 2 6) (ts-probability-pack-reference 2 6 index 0)
      (ts-fe-joined 1 7) (ts-probability-pack-reference 1 7 index 0) (ts-probability-pack-reference 0 8 index 0))
   :in-theory (union-theories '(ts-row-eval-constant-width-concat ts-fe-chunk-uses-the-low-nibble ts-row-eval-of-integer (:e zp) (:e nfix)
       (:e unsigned-byte-p) (:e natp) (:e integerp) (:e binary-+) (:e bitp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-fe-operand () (ts-norm-a "a_operand" nil))
(defun ts-fe-negative () (ts-qd-signed-bit (ts-fe-operand)))
(defun ts-fe-endpoint () (ts-slow-select (ts-fe-negative) 0 (ts-slow-select (m5d-vg-test '< (ts-fe-operand) 4096) 0 1)))
(defun ts-fe-index () (ts-slow-select (ts-fe-negative) 0 (s14-public-limit-term 12 (ts-fe-operand))))
(defun ts-fe-issue-guard (pc) (m5d-vg-all (list (ts-factor-cursor pc 1) (ts-head-clock-sized 64 (ts-fe-operand))
     (ts-head-clock-sized 48 (ts-exp-ss-source)))))
(defun ts-fe-control (pc field actual)
 (ts-qd-selected (ts-fe-issue-guard pc)
  (case field (:enable (if actual (ts-fe-ce 0) (ts-slow-select (ts-fe-endpoint) 0 1)))
    (:endpoint (if actual (ts-exp-field "endpoint_select_q" t) (ts-fe-endpoint)))
    (otherwise (ts-slow-select (ts-fe-endpoint) 0 (if actual (ts-fe-base 0) (svex-call 'concat (list 2 0 (ts-fe-index)))))))))
(ts-factor-compare (ts-fe-control 48 :enable t) (ts-fe-control 48 :enable nil) ts-fe-48-enable)
(ts-factor-compare (ts-fe-control 48 :endpoint t) (ts-fe-control 48 :endpoint nil) ts-fe-48-endpoint)
(ts-factor-compare (ts-fe-control 48 :address t) (ts-fe-control 48 :address nil) ts-fe-48-address)
(ts-factor-compare (ts-fe-control 76 :enable t) (ts-fe-control 76 :enable nil) ts-fe-76-enable)
(ts-factor-compare (ts-fe-control 76 :endpoint t) (ts-fe-control 76 :endpoint nil) ts-fe-76-endpoint)
(ts-factor-compare (ts-fe-control 76 :address t) (ts-fe-control 76 :address nil) ts-fe-76-address)

(local (defthmd ts-fe-slow-mux
 (implies (bitp (svex-eval x env))
   (equal (svex-eval (ts-slow-select x yes no) env) (if (equal (svex-eval x env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :cases ((equal (svex-eval x env) 0)) :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-fe-numeric-less-test
 (implies (unsigned-byte-p 64 (svex-eval x env)) (equal (svex-eval (m5d-vg-test '< x 4096) env) (if (< (svex-eval x env) 4096) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term 4vec-concat bool->vec svex-eval svexlist-eval svex-apply 4vec-< 2vec-p 4vec-fix 4vec-p)))))
(local (defthmd ts-fe-slow-less-mux
 (implies (unsigned-byte-p 64 (svex-eval x env))
   (equal (svex-eval (ts-slow-select (m5d-vg-test '< x 4096) 0 1) env) (if (< (svex-eval x env) 4096) 0 1)))
 :hints (("Goal" :cases ((< (svex-eval x env) 4096)) :in-theory (union-theories '(ts-fe-slow-mux ts-fe-numeric-less-test ts-row-eval-of-integer (:e bitp) (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-fe-sign-and-low-bits
 (implies (unsigned-byte-p 64 (svex-eval x env))
   (and (equal (svex-eval (ts-qd-signed-bit x) env) (loghead 1 (logtail 63 (svex-eval x env))))
        (equal (svex-eval (s14-public-limit-term 12 x) env) (loghead 12 (svex-eval x env)))))
 :hints (("Goal" :in-theory (enable ts-qd-signed-bit s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat
    4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core 2vec-p 2vec->val)))))
(local (fgl::def-fgl-thm ts-fe-signed-clip-properties
 (implies (unsigned-byte-p 64 a)
   (let ((i (s14-exp-index-of a)) (negative (loghead 1 (logtail 63 a))))
    (and (bitp negative)
         (equal (if (equal negative 1) 0 (if (< a 4096) 0 1)) (if (equal i 4096) 1 0))
         (implies (not (equal i 4096)) (and (unsigned-byte-p 12 i) (equal (if (equal negative 1) 0 (loghead 12 a)) i))))))
 :rule-classes nil))
(local (defthmd ts-fe-the-address-and-endpoint-implement-signed-clipping
 (let* ((a (svex-eval (ts-fe-operand) env)) (i (s14-exp-index-of a)))
  (implies (unsigned-byte-p 64 a)
   (and (equal (svex-eval (ts-fe-endpoint) env) (if (equal i 4096) 1 0))
        (implies (not (equal i 4096)) (and (unsigned-byte-p 12 i)
               (equal (svex-eval (ts-fe-index) env) i))))))
 :hints (("Goal" :use ((:instance ts-fe-signed-clip-properties (a (svex-eval (ts-fe-operand) env))))
    :in-theory (union-theories '(ts-fe-endpoint ts-fe-negative ts-fe-index ts-fe-slow-mux ts-fe-slow-less-mux
      ts-fe-sign-and-low-bits ts-row-eval-of-integer (:e integerp) (:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-fe-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fe-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-fe-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-fe-known-equality m5d-vg-all ts-fe-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(defun ts-fe-request-p (pc env)
 (and (member-equal pc '(48 76)) (ts-factor-clock-p pc 1 env)
   (unsigned-byte-p 64 (svex-eval (ts-fe-operand) env)) (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) env))))
(local (defthmd ts-fe-request-guard-value
 (implies (ts-fe-request-p pc env) (equal (svex-eval (ts-fe-issue-guard pc) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fe-request-p ts-fe-issue-guard ts-fe-cursor-value ts-product-clock-defined-size-makes-the-test-true
      ts-fe-eval-bitand m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e equal) (:e consp)
      (:e integerp) (:e natp) (:e 4vec-bitand) (:e car) (:e cdr) (:e endp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fe-port (field actual)
 (case field (:enable (if actual (ts-fe-ce 0) (ts-slow-select (ts-fe-endpoint) 0 1)))
    (:endpoint (if actual (ts-exp-field "endpoint_select_q" t) (ts-fe-endpoint)))
    (otherwise (ts-slow-select (ts-fe-endpoint) 0 (if actual (ts-fe-base 0) (svex-call 'concat (list 2 0 (ts-fe-index))))))))
(local (defthmd ts-fe-checked-ports
 (implies (and (member-equal pc '(48 76)) (member-equal field '(:enable :endpoint :address)))
   (equal (svex-eval (ts-fe-control pc field t) env) (svex-eval (ts-fe-control pc field nil) env)))
 :hints (("Goal" :use (ts-fe-48-enable ts-fe-48-endpoint ts-fe-48-address ts-fe-76-enable ts-fe-76-endpoint ts-fe-76-address)
   :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-fe-control-is-guarded-port
 (equal (ts-fe-control pc field actual) (ts-qd-selected (ts-fe-issue-guard pc) (ts-fe-port field actual)))
 :hints (("Goal" :in-theory (enable ts-fe-control ts-fe-port)))))
(local (defthmd ts-fe-both-instructions-agree-at-the-ports
 (implies (and (ts-fe-request-p pc env) (member-equal field '(:enable :endpoint :address)))
   (equal (svex-eval (ts-fe-port field t) env) (svex-eval (ts-fe-port field nil) env)))
 :hints (("Goal" :use (ts-fe-request-guard-value ts-fe-checked-ports
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-fe-issue-guard pc)) (rhs (ts-fe-port field t)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-fe-issue-guard pc)) (rhs (ts-fe-port field nil))))
  :in-theory (union-theories '(ts-fe-control-is-guarded-port ts-qd-selected ts-fe-request-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fe-attention-and-swiglu-issue-at-the-clamped-index
 (let ((i (s14-exp-index-of (svex-eval (ts-fe-operand) env))))
  (implies (ts-fe-request-p pc env)
    (and (equal (svex-eval (ts-exp-field "endpoint_select_q" t) env) (if (equal i 4096) 1 0))
         (equal (svex-eval (ts-fe-ce 0) env) (if (equal i 4096) 0 1))
         (implies (not (equal i 4096)) (and (unsigned-byte-p 12 i) (equal (svex-eval (ts-fe-base 0) env) (* 4 i)))))))
 :hints (("Goal" :cases ((equal (s14-exp-index-of (svex-eval (ts-fe-operand) env)) 4096))
   :use (ts-fe-the-address-and-endpoint-implement-signed-clipping (:instance ts-probability-aligned-address-and-lookup-stay-in-range
       (index (s14-exp-index-of (svex-eval (ts-fe-operand) env))))
     (:instance ts-fe-both-instructions-agree-at-the-ports (field :address)) (:instance ts-fe-both-instructions-agree-at-the-ports (field :enable))
     (:instance ts-fe-both-instructions-agree-at-the-ports (field :endpoint)))
   :in-theory (union-theories '(ts-fe-request-p ts-fe-port ts-fe-slow-mux ts-row-eval-constant-width-concat ts-row-eval-of-integer
     (:e bitp) (:e member-equal) (:e equal) (:e natp) (:e not) (:e integerp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-fe-result (next)
 (ts-slow-select (ts-exp-field "endpoint_select_q" next) 121 (if next (ts-exp-next-payload 0) (ts-engine-lut-high-word 0))))
(defthmd ts-fe-both-core-lookups-select-the-exact-trained-table-word
 (implies (ts-fe-request-p pc env)
   (equal (svex-eval (ts-fe-result t) env) (nth (s14-exp-index-of (svex-eval (ts-fe-operand) env)) (exp-words))))
 :hints (("Goal" :cases ((equal (s14-exp-index-of (svex-eval (ts-fe-operand) env)) 4096))
  :use (ts-fe-attention-and-swiglu-issue-at-the-clamped-index
     (:instance ts-fe-the-eight-captured-core-banks-return-the-trained-exponential (index (s14-exp-index-of (svex-eval (ts-fe-operand) env)))))
  :in-theory (union-theories '(ts-fe-result ts-fe-slow-mux s14-exp-endpoint-121 ts-row-eval-of-integer (:e bitp) (:e integerp) (:e equal))
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
