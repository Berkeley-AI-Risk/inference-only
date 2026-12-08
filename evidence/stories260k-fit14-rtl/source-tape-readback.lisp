(in-package "SV")

(include-book "source-tape-storage" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-words" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-weight-port" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s260-tape-frame-vars* '("we" "re" "slot" "pos" "d" "old" "ram"))
(defconst *s260-tape-frame-ports* '(("tape_ram" . "CEA") ("tape_ram" . "CEB") "length" ("core" . "tape_addr") "tape_write_data"
                                 ("tape_ram" . "bp_reg_sync") ("tape_ram" . "ram_MEM")))
(defconst *s260-tape-frame-outs* '(("tape_ram" . "ram_MEM") ("core" . "tape_data")))
(defund s260-tape-mode-bindings () (cons '("clk" . 0) (pairlis$ (s260-path-keys (s260-child-paths '("tape_ram")
                                      '("bit_width_d0" "bit_width_d1" "bit_width_a0" "bit_width_a1"))) '(9 9 11 11))))
(defund s260-tape-output-equations ()
  (list *s260-tape-next-memory* (svex-call 'partsel (list 0 9 (caddr *s260-tape-next-q*)))))
(defthmd s260-full-tape-equations-checked
 (and (equal (cons '("clk" . 0) (cdr (s260-tape-mode-bindings))) (s260-tape-mode-bindings))
      (s260-bound-fixed-words-p (cdr (s260-tape-mode-bindings)) (s260-source-configuration))
      (s260-configured-port-step-okp *s260-tape-frame-outs* *s260-tape-frame-ports* *s260-tape-frame-vars*
           (s260-tape-output-equations) (s260-instrumented-ports) (car (s260-machine)) (s260-tape-mode-bindings)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-tape-mode-bindings) (:e cdr) (:e car) (:e cons) (:e s260-source-configuration)
            (:e s260-bound-fixed-words-p) (:e s260-configured-port-step-okp) (:e s260-tape-output-equations)
            (:e s260-instrumented-ports) (:e s260-machine)) (theory 'minimal-theory)))))
(defthmd s260-configured-tape-edge
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
        (equal (s260-port-values *s260-tape-frame-outs* post)
               (svexlist-eval (s260-tape-output-equations) (pairlis$ *s260-tape-frame-vars* (s260-port-values *s260-tape-frame-ports* pre))))))
 :hints (("Goal" :use (s260-full-tape-equations-checked
          (:instance s260-bound-low-clock-and-fixed-words (al (cdr (s260-tape-mode-bindings))) (fixed (s260-source-configuration)) (rst (car pins)) (rx (cadr pins)))
          (:instance s260-configured-port-step-denotes (outputs *s260-tape-frame-outs*) (inputs *s260-tape-frame-ports*) (locals *s260-tape-frame-vars*)
              (exprs (s260-tape-output-equations)) (table (s260-instrumented-ports)) (next (car (s260-machine))) (bindings (s260-tape-mode-bindings))
              (fixed (s260-source-configuration)) (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-select-low-nine
  (equal (4vec-part-select 0 9 x) (4vec-concat 9 x 0))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-concat 4vec-zero-ext 4vec-rsh 4vec-shift-core 2vec-p 2vec->val 4vec->upper 4vec->lower))))
(defthmd s260-tape-equivalent-outputs
 (equal (svex-eval (svex-call 'partsel (list 0 9 x)) env)
        (svex-eval (svex-call 'concat (list 9 x 0)) env))
 :hints (("Goal" :in-theory (union-theories '(s260-evaluate-array-part-select s260-evaluate-array-concat s260-integer-svex-eval
            s260-select-low-nine (:e integerp)) (theory 'minimal-theory)))))
(defthmd s260-eval-tape-output-crop
 (equal (svexlist-eval (s260-tape-output-equations) env) (list (svex-eval *s260-tape-next-memory* env) (svex-eval *s260-tape-next-q* env)))
 :hints (("Goal" :use ((:instance s260-tape-equivalent-outputs (x (caddr *s260-tape-next-q*))))
             :in-theory (union-theories '(s260-tape-output-equations
                (:e svex-call) (:e cdr) (:e car) svexlist-eval-of-cons svexlist-eval-nil) (theory 'minimal-theory)))))

(defthmd s260-tape-rsh-zero
 (equal (4vec-rsh 0 x) (4vec-fix x))
 :hints (("Goal" :in-theory (enable 4vec-rsh 4vec-shift-core))))
(defthmd s260-tape-eval-rsh
 (equal (svex-eval (svex-call 'rsh (list a x)) env) (4vec-rsh (svex-eval a env) (svex-eval x env)))
 :hints (("Goal" :in-theory (e/d (svex-apply) (svex-call svex-eval 4vec-rsh)))))
(defthmd s260-tape-variable-value
 (implies (member-equal name '("ram" "d" "old")) (equal (svex-eval name env) (svex-env-lookup name env)))
 :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-var->name))))
(defthmd s260-four-state-shift-at-lane
 (implies (and (natp n) (member-equal name '("ram" "d" "old")))
    (equal (svex-eval (s260-tape-shift-name n name) env) (4vec-rsh n (svex-env-lookup name env))))
 :hints (("Goal" :in-theory (e/d (s260-tape-shift-name s260-tape-variable-value s260-tape-eval-rsh s260-tape-rsh-zero s260-integer-svex-eval svex-apply nfix natp zp)
                           (svex-call 4vec-rsh svex-eval svex-env-lookup)))))
(defthmd s260-upper-and-lower-written-bit
 (implies (and (natp index) (natp lane))
    (let ((next (4vec-part-install index 1 old (4vec-rsh lane d))))
      (and (equal (4vec->upper next) (logapp index (4vec->upper old) (logapp 1 (logtail lane (4vec->upper d)) (logtail (1+ index) (4vec->upper old)))))
           (equal (4vec->lower next) (logapp index (4vec->lower old) (logapp 1 (logtail lane (4vec->lower d)) (logtail (1+ index) (4vec->lower old))))))))
 :hints (("Goal" :in-theory (enable 4vec-part-install 4vec-concat 4vec-rsh 4vec-shift-core 2vec-p 2vec->val 4vec->upper 4vec->lower natp))))
(defthmd s260-tape-lanes-four-state
 (implies (and (natp lane) (natp start))
   (let* ((val (svex-eval (s260-tape-lanes n lane start) env)) (ram (svex-env-lookup "ram" env)) (d (svex-env-lookup "d" env)))
     (and (equal (4vec->upper val) (s260-tape-installed-bits n lane start (4vec->upper d) (4vec->upper ram)))
          (equal (4vec->lower val) (s260-tape-installed-bits n lane start (4vec->lower d) (4vec->lower ram))))))
 :hints (("Goal" :induct (s260-tape-lanes n lane start)
     :in-theory (e/d (s260-tape-lanes s260-tape-installed-bits s260-four-state-shift-at-lane s260-upper-and-lower-written-bit
                         s260-evaluate-array-part-install s260-integer-svex-eval)
                      (4vec-part-install 4vec->upper 4vec->lower 4vec-rsh s260-tape-shift-name svex-eval svex-env-lookup)))))

(defthmd s260-bit-after-installing-tape-data
 (implies (and (unsigned-byte-p 11 probe) (unsigned-byte-p 8 slot) (natp b) (< b 9)
               (integerp d) (integerp ram))
   (equal (logbit (+ b (* 9 probe)) (s260-tape-installed-bits 9 0 (* 9 slot) d ram))
          (if (equal slot probe) (logbit b d) (logbit (+ b (* 9 probe)) ram))))
 :hints (("Goal" :cases ((< probe slot) (equal slot probe))
          :use ((:instance s260-tape-written-bits-frame (n 9) (lane 0) (start (* 9 slot)) (i (+ b (* 9 probe)))))
          :in-theory (e/d (unsigned-byte-p integer-range-p natp) (s260-tape-installed-bits logbit bitops::logbit-to-logbitp)))))
(defthmd s260-word-after-nine-bits
 (implies (and (unsigned-byte-p 11 probe) (unsigned-byte-p 8 slot) (integerp d) (integerp ram))
  (equal (s260-tape-word probe (s260-tape-installed-bits 9 0 (* 9 slot) d ram))
     (if (equal probe slot) (loghead 9 d) (s260-tape-word probe ram))))
 :hints (("Goal" :use ((:instance s260-bit-after-installing-tape-data (b 0))
                (:instance s260-tape-word-assembled (n 9) (ptr (* 9 probe)) (ram (s260-tape-installed-bits 9 0 (* 9 slot) d ram)))
                       (:instance s260-tape-word-assembled (n 9) (ptr (* 9 probe)))
                       (:instance s260-tape-word-assembled (n 9) (ptr 0) (ram d)))
          :expand ((:free (ptr x) (s260-tape-word-bits 0 ptr x)) (:free (ptr x) (s260-tape-word-bits 1 ptr x)) (:free (ptr x) (s260-tape-word-bits 2 ptr x)) (:free (ptr x) (s260-tape-word-bits 3 ptr x)) (:free (ptr x) (s260-tape-word-bits 4 ptr x)) (:free (ptr x) (s260-tape-word-bits 5 ptr x)) (:free (ptr x) (s260-tape-word-bits 6 ptr x)) (:free (ptr x) (s260-tape-word-bits 7 ptr x)) (:free (ptr x) (s260-tape-word-bits 8 ptr x)) (:free (ptr x) (s260-tape-word-bits 9 ptr x)))
          :in-theory (e/d (s260-tape-word s260-tape-word-bits s260-bit-after-installing-tape-data)
                          (s260-tape-installed-bits logbit bitops::logbit-to-logbitp)))))

(defthmd s260-normalize-tape-preserves-value
 (implies (s260-binding-agrees-p bindings env)
          (equal (svex-eval (s260-normalize-tape x bindings) env) (svex-eval x env)))
 :hints (("Goal" :in-theory (enable s260-normalize-tape s260-known-bindings-evaluate s260-agreeing-bindings-equivalent))))
(defund s260-physical-tape-word (slot mem)
 (4vec-part-select (* 9 (nfix slot)) 9 mem))
(defthmd s260-physical-tape-word-components
 (equal (s260-physical-tape-word slot mem)
        (4vec (s260-tape-word slot (4vec->upper mem)) (s260-tape-word slot (4vec->lower mem))))
 :hints (("Goal" :in-theory (enable s260-physical-tape-word s260-tape-word 4vec-part-select 4vec-rsh 4vec-shift-core
                       4vec-zero-ext 4vec->upper 4vec->lower 2vec-p 2vec->val))))
(defthmd s260-tape-data-nine
 (equal (4vec-concat 9 d 0) (4vec (loghead 9 (4vec->upper d)) (loghead 9 (4vec->lower d))))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val))))
(defthmd s260-physical-tape-high-frame
 (implies (unsigned-byte-p 11 probe)
   (equal (s260-physical-tape-word probe (4vec-concat 18432 ram 0))
          (s260-physical-tape-word probe ram)))
 :hints (("Goal" :use ((:instance s260-read-under-high-extension (offset (* 9 probe)) (width 9) (bits 18432) (mem ram) (high 0)))
                 :in-theory (e/d (s260-physical-tape-word unsigned-byte-p integer-range-p) (4vec-concat 4vec-part-select)))))
(defthmd s260-stored-tape-lanes-denote
 (implies (and (unsigned-byte-p 11 probe) (unsigned-byte-p 8 slot))
   (equal (s260-physical-tape-word probe (svex-eval (s260-tape-lanes 9 0 (* 9 slot)) env))
          (if (equal slot probe) (4vec-concat 9 (svex-env-lookup "d" env) 0)
              (s260-physical-tape-word probe (svex-env-lookup "ram" env)))))
 :hints (("Goal" :in-theory (e/d (s260-tape-lanes-four-state s260-physical-tape-word-components
                          s260-tape-data-nine s260-word-after-nine-bits) (s260-tape-installed-bits s260-tape-lanes
          svex-eval svex-env-lookup s260-tape-word 4vec-concat 4vec)))))
(defthmd s260-physical-tape-read-shift
 (implies (natp slot)
  (equal (4vec-concat 9 (4vec-rsh (* 9 slot) ram) 0) (s260-physical-tape-word slot ram)))
 :hints (("Goal" :in-theory (enable s260-physical-tape-word 4vec-part-select 4vec-rsh 4vec-shift-core
                         4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val natp))))

(defthmd s260-tape-disabled-expressions
 (and (equal (s260-normalize-tape *s260-tape-next-memory* '(("we" . 0))) (s260-tape-expected-rhs t 0 0))
      (equal (s260-normalize-tape *s260-tape-next-q* '(("re" . 0))) (s260-tape-expected-rhs nil 0 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-normalize-tape) (:e s260-tape-expected-rhs)) (theory 'minimal-theory)))))
(defthmd s260-actual-tape-write-expression
 (let ((we (svex-env-lookup "we" env)) (slot (svex-env-lookup "slot" env)))
   (implies (and (bitp we) (implies (equal we 1) (unsigned-byte-p 8 slot)))
      (equal (svex-eval *s260-tape-next-memory* env)
             (svex-eval (s260-tape-expected-rhs t we (if (equal we 1) slot 0)) env))))
 :hints (("Goal" :cases ((equal (svex-env-lookup "we" env) 1)) :do-not '(preprocess)
        :use (s260-tape-disabled-expressions
          (:instance s260-normalize-tape-preserves-value (x *s260-tape-next-memory*) (bindings '(("we" . 0))))
          (:instance s260-normalize-tape-preserves-value (x *s260-tape-next-memory*)
              (bindings (list '("we" . 1) (cons "slot" (svex-env-lookup "slot" env)))))
          (:instance s260-tape-rhs-denotes-nine-lanes (w t) (en 1) (slot (svex-env-lookup "slot" env))))
        :in-theory (union-theories '(s260-tape-native-rhs s260-binding-agrees-p unsigned-byte-p integer-range-p bitp
           (:e s260-binding-agrees-p) (:e consp) (:e svar-p) (:e integerp) (:e bitp) (:e booleanp) (:e equal) (:e expt)
           (:e car) (:e cdr) car-cons cdr-cons (:e not)) (theory 'minimal-theory)))))
(defthmd s260-actual-tape-read-expression
 (let ((re (svex-env-lookup "re" env)) (pos (svex-env-lookup "pos" env)))
   (implies (and (bitp re) (implies (equal re 1) (unsigned-byte-p 7 pos)))
      (equal (svex-eval *s260-tape-next-q* env)
             (svex-eval (s260-tape-expected-rhs nil re (if (equal re 1) pos 0)) env))))
 :hints (("Goal" :cases ((equal (svex-env-lookup "re" env) 1)) :do-not '(preprocess)
        :use (s260-tape-disabled-expressions
          (:instance s260-normalize-tape-preserves-value (x *s260-tape-next-q*) (bindings '(("re" . 0))))
          (:instance s260-normalize-tape-preserves-value (x *s260-tape-next-q*)
              (bindings (list '("re" . 1) (cons "pos" (svex-env-lookup "pos" env)))))
          (:instance s260-tape-rhs-denotes-nine-lanes (w nil) (en 1) (slot (svex-env-lookup "pos" env))))
        :in-theory (union-theories '(s260-tape-native-rhs s260-binding-agrees-p unsigned-byte-p integer-range-p bitp
           (:e s260-binding-agrees-p) (:e consp) (:e svar-p) (:e integerp) (:e bitp) (:e booleanp) (:e equal) (:e expt)
           (:e car) (:e cdr) car-cons cdr-cons (:e not)) (theory 'minimal-theory)))))
(defthmd s260-four-state-physical-store
 (let ((we (svex-env-lookup "we" env)) (slot (svex-env-lookup "slot" env)))
   (implies (and (unsigned-byte-p 11 probe) (bitp we) (implies (equal we 1) (unsigned-byte-p 8 slot)))
    (equal (s260-physical-tape-word probe (svex-eval *s260-tape-next-memory* env))
      (if (and (equal we 1) (equal probe slot)) (4vec-concat 9 (svex-env-lookup "d" env) 0)
          (s260-physical-tape-word probe (svex-env-lookup "ram" env))))))
 :hints (("Goal" :cases ((equal (svex-env-lookup "we" env) 1)) :do-not '(preprocess)
   :use (s260-actual-tape-write-expression)
   :in-theory (union-theories '(s260-tape-expected-rhs s260-evaluate-array-concat s260-integer-svex-eval
             s260-physical-tape-high-frame s260-stored-tape-lanes-denote s260-tape-variable-value
             acl2::nfix-when-natp natp unsigned-byte-p integer-range-p bitp (:e integerp) (:e expt)
             (:e member-equal) (:e nfix) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-four-state-physical-fetch
 (let ((re (svex-env-lookup "re" env)) (pos (svex-env-lookup "pos" env)))
   (implies (and (bitp re) (implies (equal re 1) (unsigned-byte-p 7 pos)))
    (equal (svex-eval *s260-tape-next-q* env)
       (if (equal re 1) (s260-physical-tape-word pos (svex-env-lookup "ram" env)) (4vec-concat 9 (svex-env-lookup "old" env) 0)))))
 :hints (("Goal" :cases ((equal (svex-env-lookup "re" env) 1)) :do-not '(preprocess)
   :use (s260-actual-tape-read-expression)
   :in-theory (union-theories '(s260-tape-expected-rhs s260-evaluate-array-concat s260-integer-svex-eval
             s260-four-state-shift-at-lane s260-physical-tape-read-shift s260-tape-variable-value
             acl2::nfix-when-natp natp unsigned-byte-p integer-range-p bitp (:e integerp) (:e expt)
             (:e member-equal) (:e nfix) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))

(defund s260-physical-tape-env (pre) (pairlis$ *s260-tape-frame-vars* (s260-port-values *s260-tape-frame-ports* pre)))
(defthmd s260-tape-env-contains-measured-pins
 (let ((env (s260-physical-tape-env pre)))
  (and (equal (svex-env-lookup "we" env) (s260-pin '("tape_ram" . "CEA") pre))
       (equal (svex-env-lookup "re" env) (s260-pin '("tape_ram" . "CEB") pre))
       (equal (svex-env-lookup "slot" env) (s260-pin "length" pre))
       (equal (svex-env-lookup "pos" env) (s260-pin '("core" . "tape_addr") pre))
       (equal (svex-env-lookup "d" env) (s260-pin "tape_write_data" pre))
       (equal (svex-env-lookup "old" env) (s260-pin '("tape_ram" . "bp_reg_sync") pre))
       (equal (svex-env-lookup "ram" env) (s260-pin '("tape_ram" . "ram_MEM") pre))))
 :hints (("Goal" :in-theory (enable s260-physical-tape-env s260-port-values s260-pin svex-env-lookup))))
(defthmd s260-tape-output-paths-as-pins
 (equal (s260-port-values *s260-tape-frame-outs* post)
    (list (s260-pin '("tape_ram" . "ram_MEM") post) (s260-pin '("core" . "tape_data") post)))
 :hints (("Goal" :in-theory (enable s260-pin s260-port-values))))
(defthmd s260-tape-word-and-bus-are-evaluated-at-real-inputs
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior pins fixed))
      (env (s260-physical-tape-env pre)))
   (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
    (and (equal (s260-pin '("tape_ram" . "ram_MEM") post) (svex-eval *s260-tape-next-memory* env))
         (equal (s260-pin '("core" . "tape_data") post) (svex-eval *s260-tape-next-q* env)))))
 :hints (("Goal" :use (s260-configured-tape-edge)
         :in-theory (union-theories '(s260-physical-tape-env s260-tape-output-paths-as-pins s260-eval-tape-output-crop
                        cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior pins fixed))
      (we (s260-pin '("tape_ram" . "CEA") pre)) (re (s260-pin '("tape_ram" . "CEB") pre))
      (slot (s260-pin "length" pre)) (pos (s260-pin '("core" . "tape_addr") pre))
      (ram (s260-pin '("tape_ram" . "ram_MEM") pre)))
   (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
      (and (implies (and (unsigned-byte-p 11 probe) (bitp we) (implies (equal we 1) (unsigned-byte-p 8 slot)))
              (equal (s260-physical-tape-word probe (s260-pin '("tape_ram" . "ram_MEM") post))
                 (if (and (equal we 1) (equal probe slot)) (4vec-concat 9 (s260-pin "tape_write_data" pre) 0)
                     (s260-physical-tape-word probe ram))))
           (implies (and (bitp re) (implies (equal re 1) (unsigned-byte-p 7 pos)))
              (equal (s260-pin '("core" . "tape_data") post)
                (if (equal re 1) (s260-physical-tape-word pos ram)
                    (4vec-concat 9 (s260-pin '("tape_ram" . "bp_reg_sync") pre) 0)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-tape-word-and-bus-are-evaluated-at-real-inputs
     (:instance s260-four-state-physical-store (env (s260-physical-tape-env (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
     (:instance s260-four-state-physical-fetch (env (s260-physical-tape-env (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))))
   :in-theory (union-theories '(s260-tape-env-contains-measured-pins) (theory 'minimal-theory)))) :rule-classes nil)
