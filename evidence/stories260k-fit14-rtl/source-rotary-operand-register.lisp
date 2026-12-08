(in-package "SV")

(include-book "source-reached-trained-weight-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Observe the configured primitive through the same source clock equations
; that supply the arithmetic argument multiplexers.

(defund s260-rotary-coefficient-contacts () '(("core" . "cos_q") ("core" . "sin_q")))
(defund s260-rotary-do-contact () '(("core" "rotary_rom" . "DO")))
(defund s260-rotary-coefficient-contact-terms ()
 (let ((word (svex-call 'partsel '(0 16 "DO")))) (list word word)))
(defthmd s260-the-source-rotary-operands-are-the-same-low-16-bits-of-the-rom
 (s260-projected-circuit-okp (s260-rotary-coefficient-contacts) (s260-rotary-do-contact) '("DO")
      (s260-rotary-coefficient-contact-terms) (s260-instrumented-ports) '(("clk" . 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-rotary-coefficient-contacts)
          (:e s260-rotary-do-contact) (:e s260-rotary-coefficient-contact-terms) (:e s260-instrumented-ports) (:e cdr))
          (theory 'minimal-theory)))))

(defthmd s260-the-inactive-rotary-low-word-is-the-old-word
 (s260-release-agrees (s260-specialize-expressions (list (s260-rotary-data-bits)) '(("CE" . 0)))
        (list (svex-call 'partsel '(0 16 "DO"))))
 :hints (("Goal" :in-theory (union-theories '((:e s260-release-agrees) (:e s260-specialize-expressions) (:e s260-rotary-data-bits)
       (:e svex-call) (:e cons) (:e binary-append) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-no-rotary-request-preserves-the-low-sixteen-bits
 (implies (equal (svex-env-lookup "CE" env) 0)
   (equal (svex-eval (s260-rotary-data-bits) env) (4vec-part-select 0 16 (svex-env-lookup "DO" env))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-the-inactive-rotary-low-word-is-the-old-word
    (:instance s260-identical-register-words-denote
       (xs (s260-specialize-expressions (list (s260-rotary-data-bits)) '(("CE" . 0))))
       (ys (list (svex-call 'partsel '(0 16 "DO")))))
    (:instance s260-specialized-expressions-denote (xs (list (s260-rotary-data-bits))) (bindings '(("CE" . 0))))
    (:instance s260-low-word-evaluation (x "DO"))
    (:instance s260-string-wire-denotes (name "DO")))
   :in-theory (union-theories '(s260-one-expression-value s260-binding-agrees-p car-cons cdr-cons
                     (:e consp) (:e endp) (:e svar-p) (:e integerp) (:e 4vec-p) (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-rotary-macro-environment-measures-the-capture-enable-and-output
 (b* ((rv (pairlis$ *s260-rotary-names* (s260-rom-values (s260-rotary-paths *s260-rotary-names*) pre fixed))))
   (and (equal (svex-env-lookup "CE" rv) (s260-pin '("core" "rotary_rom" . "CE") pre))
        (equal (svex-env-lookup "DO" rv) (s260-pin '("core" "rotary_rom" . "DO") pre))))
 :hints (("Goal" :in-theory (enable s260-rom-values s260-rotary-paths s260-pin svex-env-lookup))))
(defthmd s260-the-rotary-low-word-holds-on-an-edge-without-a-read
 (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration))))
   (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (equal (s260-pin '("core" "rotary_rom" . "CE") pre) 0))
     (equal (4vec-part-select 0 16 (s260-pin '("core" "rotary_rom" . "DO") post))
            (4vec-part-select 0 16 (s260-pin '("core" "rotary_rom" . "DO") pre)))))
 :hints (("Goal" :do-not '(preprocess) :use (
   s260-rotary-source-edge
   (:instance s260-rotary-macro-environment-measures-the-capture-enable-and-output (pre (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))) (fixed (s260-source-configuration)))
   (:instance s260-no-rotary-request-preserves-the-low-sixteen-bits (env (pairlis$ *s260-rotary-names* (s260-rom-values (s260-rotary-paths *s260-rotary-names*) (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))) (s260-source-configuration)))))
   (:instance s260-rotary-low-bits-denote (env (pairlis$ *s260-rotary-names* (s260-rom-values (s260-rotary-paths *s260-rotary-names*) (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))) (s260-source-configuration))))))
  :in-theory (union-theories '(s260-one-port-value s260-one-expression-value s260-pin (:e s260-rotary-paths) (:e svar) (:e consp) car-cons cdr-cons cons-equal)
                        (theory 'minimal-theory)))))
(defthmd s260-the-fetched-rotary-register-contains-the-original-encoded-word
 (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration))))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (natp i) (< i 1024)
        (equal (s260-pin '("core" "rotary_rom" . "AD") pre) (* 16 i))
        (equal (s260-pin '("core" "rotary_rom" . "CE") pre) 1))
      (equal (4vec-part-select 0 16 (s260-pin '("core" "rotary_rom" . "DO") post))
           (loghead 16 (nth i (s260-trained-rom-words :rotary))))))
 :hints (("Goal" :do-not '(preprocess) :use (
    s260-rotary-source-edge (:instance s260-rotary-physical-input-env (pre (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))
    (:instance s260-rotary-read-selected (old (s260-pin '("core" "rotary_rom" . "DO") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))))))
  :in-theory (union-theories '(s260-one-port-value s260-one-expression-value s260-pin (:e s260-rotary-paths) (:e svar) (:e consp) car-cons cdr-cons cons-equal)
                        (theory 'minimal-theory)))))

(defund s260-saved-rotary-output (prior fixed)
  (car (s260-port-values
        (s260-rotary-do-contact)
        (svex-alist-eval (s260-instrumented-ports)
                         (s260-driving-env prior 0 1 1 fixed)))))

(defthmd s260-the-instrumented-rotary-output-carries-across-the-service-edge
  (and (s260-high-regs-preserved-p (s260-rotary-do-contact)
                                   (s260-instrumented-ports) (car (s260-machine)))
       (s260-low-regs-ignore-rx-p (s260-rotary-do-contact) (s260-instrumented-ports)))
  :hints (("Goal" :in-theory (union-theories
          '((:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p)
            (:e s260-rotary-do-contact) (:e s260-instrumented-ports) (:e s260-machine) (:e car))
          (theory 'minimal-theory)))))

(defthmd s260-rotary-output-samples-the-saved-register
  (b* (((mv next pre post) (s260-instrumented-rise prior pins fixed))
       (path '("core" "rotary_rom" . "DO")))
    (and (equal (s260-saved-rotary-output next fixed) (s260-pin path post))
         (implies (equal (car pins) 1)
                  (equal (s260-pin path pre) (s260-saved-rotary-output prior fixed)))))
  :hints (("Goal" :use
           (s260-the-instrumented-rotary-output-carries-across-the-service-edge
            (:instance s260-register-carry-denotes
             (paths (s260-rotary-do-contact)) (table (s260-instrumented-ports))
             (next (car (s260-machine))) (rx (cadr pins)) (rst (car pins))
             (before (svex-alist-eval (car (s260-machine))
                                     (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
            (:instance s260-registers-ignore-serial-denotes
             (paths (s260-rotary-do-contact)) (table (s260-instrumented-ports))
             (before prior) (rx (cadr pins))))
           :in-theory (union-theories
                       '(s260-saved-rotary-output s260-instrumented-rise
                         s260-rotary-do-contact s260-one-port-value s260-pin cons-equal mv-nth (:e zp) car-cons cdr-cons)
                       (theory 'minimal-theory)))))

(defthmd s260-rotary-fetch-survives-the-following-idle-edge
  (b* ((fixed (s260-source-configuration))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-instrumented-rise s2 (list 1 issue-rx) fixed))))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (natp i) (< i 1024)
                  (equal (s260-pin '("core" "rotary_rom" . "AD") fetch) (* 16 i))
                  (equal (s260-pin '("core" "rotary_rom" . "CE") fetch) 1)
                  (equal (s260-pin '("core" "rotary_rom" . "CE") wait) 0))
             (equal (4vec-part-select 0 16 (s260-pin '("core" "rotary_rom" . "DO") issue))
                    (loghead 16 (nth i (s260-trained-rom-words :rotary))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-fetched-rotary-register-contains-the-original-encoded-word (pins (list 1 fetch-rx)))
                 (:instance s260-the-rotary-low-word-holds-on-an-edge-without-a-read
                  (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration))))
                  (pins (list 1 wait-rx)))
                 (:instance s260-rotary-output-samples-the-saved-register (pins (list 1 fetch-rx)) (fixed (s260-source-configuration)))
                 (:instance s260-rotary-output-samples-the-saved-register
                  (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration))))
                  (pins (list 1 wait-rx)) (fixed (s260-source-configuration)))
                 (:instance s260-rotary-output-samples-the-saved-register
                  (prior (mv-nth 0 (s260-instrumented-rise
                                    (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                    (list 1 wait-rx) (s260-source-configuration))))
                  (pins (list 1 issue-rx)) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-bit-pins-are-four-state (:e 4vec-p) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-rotary-data-binding-denotes-its-four-state-value
  (equal (svex-env-lookup "DO" (list (cons "DO" v))) (4vec-fix v))
  :hints (("Goal" :in-theory (enable svex-env-lookup))))

(defthmd s260-the-rotary-coefficient-samples-are-the-low-part-of-the-rom
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (word (4vec-part-select 0 16 (s260-pin '("core" "rotary_rom" . "DO") pre))))
    (and (equal (s260-core-pin "cos_q" pre) word)
         (equal (s260-core-pin "sin_q" pre) word)))
  :hints (("Goal" :use (s260-the-source-rotary-operands-are-the-same-low-16-bits-of-the-rom
                        (:instance s260-projected-circuit-denotes
                         (outputs (s260-rotary-coefficient-contacts))
                         (inputs (s260-rotary-do-contact))
                         (locals '("DO")) (exprs (s260-rotary-coefficient-contact-terms))
                         (table (s260-instrumented-ports)) (pins '(("clk" . 0)))
                         (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))
                        (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories
                       '(s260-instrumented-rise mv-nth (:e zp) s260-rotary-coefficient-contact-terms
                         s260-rotary-do-contact s260-rotary-coefficient-contacts s260-core-pin
                         s260-pin s260-port-values svexlist-eval s260-low-word-evaluation
                         s260-string-wire-denotes s260-rotary-data-binding-denotes-its-four-state-value
                         (:e stringp) 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup
                         pairlis$ cons-equal car-cons cdr-cons (:e consp) (:e equal))
                       (theory 'minimal-theory)))))

(defthmd s260-the-rotary-operand-samples-are-original-ports
  (and (s260-original-name-p '("core" . "cos_q"))
       (s260-original-name-p '("core" . "sin_q")))
  :hints (("Goal" :in-theory (union-theories
                       '((:e s260-original-name-p)) (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-trained-rotary-word-reaches-both-coefficient-inputs-after-one-idle-edge
  (b* ((fixed (s260-source-configuration))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (word (loghead 16 (nth i (s260-trained-rom-words :rotary)))))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (natp i) (< i 1024)
                  (equal (s260-pin '("core" "rotary_rom" . "AD") fetch) (* 16 i))
                  (equal (s260-pin '("core" "rotary_rom" . "CE") fetch) 1)
                  (equal (s260-pin '("core" "rotary_rom" . "CE") wait) 0))
             (and (equal (s260-core-pin "cos_q" issue) word)
                  (equal (s260-core-pin "sin_q" issue) word))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-rotary-fetch-survives-the-following-idle-edge
                 s260-the-rotary-operand-samples-are-original-ports
                 (:instance s260-the-rotary-coefficient-samples-are-the-low-part-of-the-rom
                  (prior (mv-nth 0 (s260-instrumented-rise
                                    (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                    (list 1 wait-rx) (s260-source-configuration))))
                  (pins (list 1 issue-rx)) (fixed (s260-source-configuration)))
                 (:instance s260-same-command-contact (path '("core" . "cos_q"))
                  (prior (mv-nth 0 (s260-instrumented-rise
                                    (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                    (list 1 wait-rx) (s260-source-configuration))))
                  (pins (list 1 issue-rx)) (fixed (s260-source-configuration)))
                 (:instance s260-same-command-contact (path '("core" . "sin_q"))
                  (prior (mv-nth 0 (s260-instrumented-rise
                                    (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                    (list 1 wait-rx) (s260-source-configuration))))
                  (pins (list 1 issue-rx)) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-core-pin) (theory 'minimal-theory))))
  :rule-classes nil)

; Relate the primitive fetch strobe to the decoded source program.

(defthmd s260-the-rotary-read-pin-is-the-second-special-bank-enable
 (equal (nth 42 (s260-port-values (s260-access-outputs) pre)) (s260-core-pin "rotary_read" pre))
 :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin nth))))
(defthmd s260-the-single-gate-environment-is-the-sampled-gate
 (equal (svex-env-lookup "gate" (pairlis$ '("gate") (list v))) (4vec-fix v))
 :hints (("Goal" :in-theory (enable svex-env-lookup))))
(defthmd s260-the-rotary-enable-is-the-same-as-the-rom-clock-enable
 (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
   (equal (s260-core-pin "rotary_read" (mv-nth 1 (s260-service-rise prior pins fixed)))
        (s260-pin '("core" "rotary_rom" . "CE") (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
 :hints (("Goal" :use ((:instance s260-pin-in-both-machine-samples (path '("core" "rotary_rom" . "CE")))
   (:instance s260-clocked-combinational-ports
       (inputs '(("core" . "rotary_read"))) (outputs '(("core" "rotary_rom" . "CE"))) (locals '("gate")) (exprs '("gate"))))
   :in-theory (union-theories '(s260-pin s260-core-pin s260-one-port-value s260-one-expression-value
      s260-string-wire-denotes s260-the-single-gate-environment-is-the-sampled-gate 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup (:type-prescription svex-env-lookup) (:e svar) (:e svar-p) (:e svex-lookup) (:e s260-machine) (:e s260-projected-circuit-okp)
      (:e car) (:e cdr) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-special-flag-suffix-is-preserved
  (equal (s260-real-bank-flags
          banks (append (s14-expected-bank-flags banks args dst readp writep) tail))
         (append (s260-real-bank-flags banks (s14-expected-bank-flags banks args dst readp writep))
                 tail))
  :hints (("Goal" :induct (s260-access-bank-names banks)
           :in-theory (union-theories '(s260-access-bank-names s260-real-bank-flags
               s14-expected-bank-flags endp atom append car-cons cdr-cons (:e consp))
                                     (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s260-real-bank-flags banks
                     (append (s14-expected-bank-flags banks args dst readp writep) tail))
                    (s260-real-bank-flags banks (s14-expected-bank-flags banks args dst readp writep))
                    (s14-expected-bank-flags banks args dst readp writep)
                    (:free (a b d) (append (cons a b) d))))))

(defthmd s260-ordinary-bank-flag-count
  (equal (len (s260-real-bank-flags banks (s14-expected-bank-flags banks args dst readp writep)))
         (len (s260-access-bank-names banks)))
  :hints (("Goal" :induct (s260-access-bank-names banks)
           :in-theory (union-theories '(s260-access-bank-names s260-real-bank-flags
                              s14-expected-bank-flags len endp atom car-cons cdr-cons (:e consp))
                              (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s260-real-bank-flags banks (s14-expected-bank-flags banks args dst readp writep))
                    (s14-expected-bank-flags banks args dst readp writep)
                    (len (s260-access-bank-names banks))
                    (:free (a b) (len (cons a b)))))))

(defthmd s260-nth-of-second-entry-in-suffix
  (equal (nth (+ 1 (len xs)) (append xs ys)) (cadr ys))
  :hints (("Goal" :in-theory (enable acl2::nth-of-append nth) :do-not-induct t)))

(defthmd s260-the-second-special-bank-enable-follows-the-ordinary-bank-list
  (equal (nth (+ 1 (len (s260-access-bank-names banks)))
              (s260-real-bank-flags banks
                (append (s14-expected-bank-flags banks args dst readp writep) tail)))
         (cadr tail))
  :hints (("Goal" :use (s260-special-flag-suffix-is-preserved
                        s260-ordinary-bank-flag-count
                        (:instance s260-nth-of-second-entry-in-suffix
                         (xs (s260-real-bank-flags banks (s14-expected-bank-flags banks args dst readp writep)))
                         (ys tail)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-the-second-special-enable-is-the-explicit-rotary-fetch
 (equal (nth 42 (s260-instruction-bank-strobes ins age store))
        (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :rotary))))
 :hints (("Goal" :use ((:instance s260-the-second-special-bank-enable-follows-the-ordinary-bank-list
         (banks *s14-model-banks*) (args (cddr ins)) (dst (caadr ins)) (readp (equal age 0)) (writep (equal store 1))
         (tail (list (s14-b (or (and (equal age 0) (s14-uses-bank (cddr ins) :weights)) (and (equal age 1) (eq (car ins) :embed))))
           (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :rotary))) (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :tape)))
           (s14-b (and (equal age 1) (eq (car ins) :lut)))))))
   :in-theory (union-theories '(s260-instruction-bank-strobes s14-b eq eql (:e s260-access-bank-names) (:e len) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-source-rotary-enable-follows-the-running-site-and-age
 (b* ((q (s260-saved-cursor prior fixed)) (ins (s260-address-instruction (nth 2 q))) (age (nth 3 q))
      (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s14-progress-domain q) (s260-compute-edge-permitted-p pre))
    (equal (s260-pin '("core" "rotary_rom" . "CE") snap)
       (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :rotary))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-strobes-for-the-actual-program-counters
   (:instance s260-the-rotary-enable-is-the-same-as-the-rom-clock-enable (pins (list 1 rx)))
   (:instance s260-the-rotary-read-pin-is-the-second-special-bank-enable (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
   (:instance s260-the-second-special-enable-is-the-explicit-rotary-fetch
    (ins (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed)))) (age (nth 3 (s260-saved-cursor prior fixed)))
    (store (if (equal (nth 3 (s260-saved-cursor prior fixed)) (1- (acl2::tp-slot (car (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed))))))) 1 0))))
   :in-theory (union-theories '(s260-measured-strobes s260-bit-pins-are-four-state (:e 4vec-p) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))

; Decode the selected trained coefficient from the physical address.

(defthmd s260-the-trained-rotary-address-packs-the-role-position-and-frequency
 (b* ((key (list :rom bank 0 pos lane)) (a (s14-flat-address key)))
   (implies (and (member-equal bank '(:cos :sin)) (natp pos) (< pos 128) (natp lane) (< lane 4))
     (and (natp a) (< a 1024) (equal (s260-address-from-pins :rotary a) key)
          (equal (s260-flat-read-port key) (* 16 a)))))
 :hints (("Goal" :cases ((eq bank :cos))
    :use ((:instance acl2::s14-row-major-digits (acl2::r (+ (if (equal bank :cos) 0 128) pos)) (acl2::j lane) (acl2::cols 4))
          (:instance acl2::s14-row-major-digits (acl2::r (if (equal bank :cos) 0 1)) (acl2::j pos) (acl2::cols 128)))
    :in-theory (e/d (s260-address-from-pins s260-flat-read-port s14-flat-address s14-read-bank member-equal)
                       (floor mod)) :nonlinearp t :do-not-induct t)))
(defthmd s260-the-rotary-table-word-is-its-reference-signed16-value
 (b* ((key (list :rom bank 0 pos lane)) (a (s14-flat-address key)) (v (nth a (s260-trained-rom-words :rotary))))
   (implies (and (member-equal bank '(:cos :sin)) (natp pos) (< pos 128) (natp lane) (< lane 4))
     (and (signed-byte-p 16 v) (equal v (acl2::tp-read key ram (s260-trained-tensors) tape)))))
 :hints (("Goal" :do-not '(preprocess) :use
   (s260-the-trained-rotary-address-packs-the-role-position-and-frequency
     (:instance s260-rotary-and-exponential-logical-addresses (i (s14-flat-address (list :rom bank 0 pos lane))))
     (:instance s260-all-rom-observer-addresses-select-the-model (bank :rotary) (i (s14-flat-address (list :rom bank 0 pos lane))))
     (:instance s260-rom-address-ignores-the-ram-and-tape (key (list :rom bank 0 pos lane)) (rom (s260-trained-tensors))))
   :in-theory (union-theories '(s260-model-at-bus-address (:e car) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-rotary-product-site-p (pc) (member-equal pc '(22 23 24 25 30 31 32 33)))
(defund s260-rotary-argument-position (pc) (if (member-equal pc '(22 24 30 32)) 1 2))
(defund s260-rotary-key (pc i pos)
 (list :rom (if (member-equal pc '(22 25 30 33)) :cos :sin) 0 pos (mod i 4)))
(defthmd s260-the-rotary-instruction-selects-its-cosine-or-sine-address
 (let* ((index (s260-rotary-argument-position pc))
        (args (cddr (s260-address-instruction pc))) (arg (s260-source-operand-template pc index)))
  (implies (and (s260-rotary-product-site-p pc) (natp i) (natp pos))
    (and (equal (s14-read-bank arg) :rotary) (natp index) (< index 4) (< index (len args))
         (equal (acl2::tp-address arg (s260-reference-index-env i j k ell pos)) (s260-rotary-key pc i pos))))
 )
 :hints (("Goal" :cases ((equal pc 22) (equal pc 23) (equal pc 24) (equal pc 25) (equal pc 30) (equal pc 31) (equal pc 32) (equal pc 33))
   :in-theory (e/d (s260-rotary-product-site-p s260-rotary-argument-position s260-rotary-key s260-source-operand-template
     s260-reference-index-env s14-read-bank acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
     (mod floor s260-address-instruction)) :do-not-induct t)))
(encapsulate ()
 (local (include-book "arithmetic-3/floor-mod/floor-mod" :dir :system))
 (defthmd s260-natural-rotary-frequency-is-below-four
  (implies (natp i) (and (natp (mod i 4)) (< (mod i 4) 4)))
  :hints (("Goal" :in-theory (disable mod)))))
(defthmd s260-rotary-frequency-and-position-fit-the-trained-image
 (implies (and (natp i) (natp pos) (< pos 128))
    (and (natp (mod i 4)) (< (mod i 4) 4)
         (natp (s14-flat-address (s260-rotary-key pc i pos)))
         (< (s14-flat-address (s260-rotary-key pc i pos)) 1024)))
 :hints (("Goal" :cases ((member-equal pc '(22 25 30 33)))
    :use (s260-natural-rotary-frequency-is-below-four
          (:instance s260-the-trained-rotary-address-packs-the-role-position-and-frequency (bank (if (member-equal pc '(22 25 30 33)) :cos :sin)) (lane (mod i 4))))
    :in-theory (e/d (s260-rotary-key) (s14-flat-address mod floor)) :do-not-induct t)))
