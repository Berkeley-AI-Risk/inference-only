(in-package "SV")

(include-book "source-copy-slot" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-serial" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-board-v2" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

; The first instruction only reads the tape, issues the copy, and stores the result.
; Check every other enable against the original circuit, including the individual
; K/V RAM and scalar-register pins. The opcode, multiply and reply pins are zero.
(defund s260-copy-quiet-paths ()
 (append '("respond" ("core" . "multiply") ("core" . "op"))
   (set-difference-equal (s260-tape-fetch-quiet-paths) '(("core" . "issue") ("core" . "store")))))
(defund s260-copy-quiet-controls ()
 (append '("busy" ("core" . "fault") ("core" . "pc") "clear") (s260-parked-engines)))
(defund s260-copy-quiet-form ()
 (svex-rewrite-top
   (s260-transfer-claim (s260-copy-observables (s260-copy-quiet-controls) nil) '(1 0 0 0 0 0)
     (s260-copy-observables (s260-copy-quiet-paths) (s260-parked-engines))
     (repeat (+ 2 (len (s260-copy-quiet-paths))) 0))))
(local (make-event (s260-lrat-equality-event '*s260-copy-quiet-proof* (s260-copy-quiet-form) -1)))
(defthmd s260-quiet-copy-evaluates
 (equal (svex-eval (s260-copy-quiet-form) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-copy-quiet-form)) (b -1) (proof *s260-copy-quiet-proof*)))
          :in-theory (union-theories '((:e s260-copy-quiet-form) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory)))))

(defthmd s260-copy-quiet-port-tables
 (and (s260-projected-paths-known-p (s260-copy-quiet-paths) (s260-instrumented-ports))
      (s260-projected-paths-known-p (s260-copy-quiet-controls) (s260-instrumented-ports))
      (s260-projected-paths-known-p (s260-parked-engines) (s260-instrumented-ports))
      (s260-projected-paths-known-p nil (s260-instrumented-ports)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-projected-paths-known-p) (:e s260-copy-quiet-paths) (:e s260-copy-quiet-controls) (:e s260-parked-engines) (:e s260-instrumented-ports)) (theory 'minimal-theory)))))
(defthmd s260-copy-guard-values
 (equal (s260-port-values (s260-copy-quiet-controls) pre)
        (list* (s260-pin "busy" pre) (s260-core-pin "fault" pre) (s260-core-pin "pc" pre) (s260-pin "clear" pre) (s260-port-values (s260-parked-engines) pre)))
 :hints (("Goal" :in-theory (enable s260-copy-quiet-controls s260-core-pin s260-pin s260-parked-engines s260-port-values))))
(defthmd s260-copy-quiet-sampled-expressions
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed)) (lo (s260-driving-env prior 0 1 rx fixed)))
  (implies (bitp rx)
    (and (equal (svexlist-eval (s260-copy-observables (s260-copy-quiet-controls) nil) lo) (s260-port-values (s260-copy-quiet-controls) pre))
         (equal (svexlist-eval (s260-copy-observables (s260-copy-quiet-paths) (s260-parked-engines)) lo)
                (append (s260-port-values (s260-copy-quiet-paths) pre) (s260-port-values (s260-parked-engines) post))))))
 :hints (("Goal" :use (s260-copy-quiet-port-tables (:instance s260-edge-contact-exprs-denote (low (s260-copy-quiet-controls)) (high nil))
      (:instance s260-edge-contact-exprs-denote (low (s260-copy-quiet-paths)) (high (s260-parked-engines))))
   :in-theory (union-theories '(s260-copy-observables (:e s260-copy-quiet-controls) s260-port-values binary-append endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory)))))
(defthmd s260-copy-quiet-result
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed)))
 (implies (and (bitp rx) (equal (s260-port-values (s260-copy-quiet-controls) pre) '(1 0 0 0 0 0)))
     (equal (append (s260-port-values (s260-copy-quiet-paths) pre) (s260-port-values (s260-parked-engines) post))
            (repeat (+ 2 (len (s260-copy-quiet-paths))) 0))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-quiet-sampled-expressions
    (:instance s260-quiet-copy-evaluates (env (s260-driving-env prior 0 1 rx fixed)))
    (:instance s260-transfer-claim-denotes (contacts (s260-copy-observables (s260-copy-quiet-controls) nil)) (words '(1 0 0 0 0 0))
       (xs (s260-copy-observables (s260-copy-quiet-paths) (s260-parked-engines))) (ys (repeat (+ 2 (len (s260-copy-quiet-paths))) 0))
       (env (s260-driving-env prior 0 1 rx fixed))))
   :in-theory (union-theories '(s260-copy-quiet-form svex-rewrite-top-correct s260-evaluate-list-of-integers (:e integer-listp)
      (:e s260-copy-quiet-paths) (:e len) (:e binary-+) (:e repeat)) (theory 'minimal-theory)))))
(defthmd s260-all-zero-words-on-append
 (equal (s260-all-zero-words-p (append xs ys)) (and (s260-all-zero-words-p xs) (s260-all-zero-words-p ys)))
 :hints (("Goal" :induct (len xs) :in-theory (enable s260-all-zero-words-p))))
(defthmd s260-split-copy-zeros
 (implies (and (equal (append (s260-port-values paths pre) (s260-port-values (s260-parked-engines) post)) zs) (s260-all-zero-words-p zs))
     (and (s260-zero-pins-p paths pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0))))
 :hints (("Goal" :use ((:instance s260-all-zero-words-on-append (xs (s260-port-values paths pre)) (ys (s260-port-values (s260-parked-engines) post)))
        s260-all-zero-observed-pins)
     :in-theory (union-theories '(s260-all-zero-words-p (:e s260-parked-engines) s260-port-values (:e endp) endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-quiet-work-and-iterative-units
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed)))
 (implies (and (bitp rx) (equal (s260-pin "busy" pre) 1) (equal (s260-core-pin "fault" pre) 0) (equal (s260-core-pin "pc" pre) 0)
          (equal (s260-pin "clear" pre) 0) (equal (s260-port-values (s260-parked-engines) pre) '(0 0)))
    (and (s260-zero-pins-p (s260-copy-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-quiet-result
   (:instance s260-split-copy-zeros (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
     (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))) (paths (s260-copy-quiet-paths)) (zs (repeat (+ 2 (len (s260-copy-quiet-paths))) 0))))
  :in-theory (union-theories '(s260-copy-guard-values (:e s260-copy-quiet-paths) (:e s260-all-zero-words-p) (:e repeat) (:e len) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory)))))

(defund s260-copy-quiet-path-p (path) (member-equal path (s260-copy-quiet-paths)))
(defund s260-copy-quiet-paths-p (paths) (subsetp-equal paths (s260-copy-quiet-paths)))
(defthmd s260-copy-quiet-pin
 (implies (and (s260-copy-quiet-path-p path) (s260-zero-pins-p (s260-copy-quiet-paths) pre)) (equal (s260-pin path pre) 0))
 :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (s260-copy-quiet-paths)) (sample pre))) :in-theory (enable s260-copy-quiet-path-p))))
(defthmd s260-copy-quiet-pins
 (implies (and (s260-copy-quiet-paths-p paths) (s260-zero-pins-p (s260-copy-quiet-paths) pre)) (equal (s260-port-values paths pre) (repeat (len paths) 0)))
 :hints (("Goal" :use ((:instance s260-zero-sublist (all (s260-copy-quiet-paths)))) :in-theory (enable s260-copy-quiet-paths-p))))
(deftheory s260-copy-observer-theory
 (union-theories '(s260-copy-quiet-pin s260-copy-quiet-pins (:e s260-copy-quiet-path-p) (:e s260-copy-quiet-paths-p)) (theory 's260-observer-low-theory)))
(defthmd s260-copy-local-rows
 (implies (and (s260-zero-pins-p (s260-copy-quiet-paths) pre) (equal (s260-core-pin "pc" pre) 0) (bitp (s260-core-pin "store" pre)))
   (and (not (s260-local-bank-rows *s14-model-banks* nil pre post))
        (equal (s260-local-bank-rows *s14-model-banks* t pre post)
           (if (eql (s260-core-pin "store" pre) 1) (list (list :token '(:token) (s260-pin-word (s260-core-pin "token_q" post) 10 t))) nil))))
 :hints (("Goal" :cases ((equal (s260-core-pin "store" pre) 1))
   :in-theory (union-theories '(s260-local-bank-rows (:e s260-scalar-write-gate) (:e nth) bitp natp (:e natp) binary-append) (theory 's260-copy-observer-theory)) :do-not-induct t)))
(defthmd s260-copy-cache-rows
 (implies (and (s260-zero-pins-p (s260-copy-quiet-paths) pre) (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
   (equal (s260-kv-half-row bank unit half writep pre post) nil))
 :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
          :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal) (theory 's260-copy-observer-theory)))))
(defthmd s260-copy-rom-and-tape-rows
 (implies (and (s260-zero-pins-p (s260-copy-quiet-paths) pre) (equal (s260-pin '("tape_ram" . "CEB") pre) 0))
    (and (not (s260-rom-rows pre post)) (not (s260-tape-row t pre post)) (not (s260-tape-row nil pre post))))
 :hints (("Goal" :in-theory (union-theories '(s260-rom-rows s260-tape-row) (theory 's260-copy-observer-theory)))))
(defthmd s260-copy-access-rows-after-fetch
 (implies (and (s260-zero-pins-p (s260-copy-quiet-paths) pre) (equal (s260-pin '("tape_ram" . "CEB") pre) 0)
                (equal (s260-core-pin "pc" pre) 0) (bitp (s260-core-pin "store" pre)))
   (and (not (s260-source-access-rows nil pre post))
        (equal (s260-source-access-rows t pre post)
           (if (eql (s260-core-pin "store" pre) 1) (list (list :token '(:token) (s260-pin-word (s260-core-pin "token_q" post) 10 t))) nil))))
 :hints (("Goal" :use (s260-copy-local-rows s260-copy-rom-and-tape-rows)
  :in-theory (union-theories '(s260-source-access-rows s260-copy-cache-rows (:e booleanp) (:e bitp) (:e member-equal)
      (:e binary-append) binary-append endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-issue-class
 (implies (and (s260-zero-pins-p (s260-copy-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0)) (bitp (s260-core-pin "issue" pre)))
    (equal (s260-issued-computation pre post) (if (eql (s260-core-pin "issue" pre) 1) '(:fast) nil)))
 :hints (("Goal" :cases ((eql (s260-core-pin "issue" pre) 1)) :use (s260-parked-engine-end-signals)
   :in-theory (union-theories '(s260-issued-computation s260-engine-launch bitp (:e eq) (:e natp) (:e nth) (:e member-equal))
      (theory 's260-copy-observer-theory)))))
(defthmd s260-copy-physical-target
 (equal (s260-source-issue-target 0 pre) '(:token))
 :hints (("Goal" :in-theory (union-theories '(s260-source-issue-target s260-observed-destinations (:e natp) (:e <) (:e nth) (:e consp)
        (:e assoc-equal) (:e eq) (:e eql) (:e equal) (:e car) (:e cdr) (:e endp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

; After the age-zero fetch the observer retains the address and owner. Issue at
; age two and writeback at age seven are the only remaining observable work.
(defund s260-copy-effects (age owner token)
 (cond ((eql age 2) (list (list :issue owner :copy (list (list '(:tape 0) token)) '(:token))))
       ((eql age 7) (list (list :write owner '(:token) token))) (t nil)))
(defund s260-copy-ghost (owner token) (list owner (list (list :tape '(:tape 0) token))))
(defthmd s260-copy-token-pin-widths
 (implies (unsigned-byte-p 9 token)
   (and (equal (s260-pin-word token 64 t) token) (equal (s260-pin-word token 10 t) token)))
 :hints (("Goal" :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val 2vec))))
(defthmd s260-copy-issue-args-on-pins
 (equal (s260-observed-args '(:tape) (list (list :tape '(:tape 0) token))
          (take 1 (s260-port-values (s260-operand-outputs) pre)) :copy pre)
        (list (list '(:tape 0) (s260-pin-word (s260-core-pin "arg0" pre) 64 t))))
 :hints (("Goal" :in-theory (enable s260-observed-args s260-port-values s260-pin s260-core-pin s260-operand-outputs))))
(defthmd s260-observer-after-first-copy-fetch
 (implies (and (s260-zero-pins-p (s260-copy-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0))
        (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0) (equal (s260-pin "busy" pre) 1) (equal (s260-pin "uart_tx" post) 1)
        (equal (s260-core-pin "pc" pre) 0) (equal (s260-core-pin "age" pre) age)
        (not (eql age 0)) (equal (s260-pin '("tape_ram" . "CEB") pre) 0)
        (equal (s260-core-pin "issue" pre) (if (eql age 2) 1 0)) (equal (s260-core-pin "store" pre) (if (eql age 7) 1 0))
        (unsigned-byte-p 9 token) (implies (eql age 2) (equal (s260-core-pin "arg0" pre) token))
        (implies (eql age 7) (equal (s260-core-pin "token_q" post) token)))
   (equal (s260-observe-source-edge pre post edge (s260-copy-ghost owner token))
      (list (list '((:uart-tx . 1)) (s260-copy-effects age owner token)) (s260-copy-ghost owner token))))
 :hints (("Goal" :cases ((eql age 2) (eql age 7)) :do-not '(preprocess)
     :use (s260-copy-access-rows-after-fetch s260-copy-rom-and-tape-rows s260-copy-issue-class s260-copy-token-pin-widths)
     :in-theory (union-theories '(s260-observe-source-edge s260-copy-effects s260-copy-ghost s260-copy-physical-target s260-copy-issue-args-on-pins
        s260-effect-rows s260-issue-events s260-reorder-source-reads s260-core-pin (:e s260-effect-rows) (:e s260-issue-events) (:e s260-pin-word)
        (:e s260-reorder-source-reads) (:e s260-operation-arity) (:e nth) (:e natp) (:e len) (:e unary--) (:e member-equal) (:e bitp)
        len take (:e zp) (:e ifix) (:e nfix) (:e not) (:e binary-+) (:e binary-append) binary-append (:e integerp)
        (:e consp) car-cons cdr-cons)
         (theory 's260-copy-observer-theory)))))

(defthmd s260-engine-carry-checked
 (let ((paths (s260-parked-engines)) (table (s260-instrumented-ports)))
    (and (s260-high-regs-preserved-p paths table (car (s260-machine))) (s260-low-regs-ignore-rx-p paths table)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-machine) (:e car) (:e s260-parked-engines)
    (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p)) (theory 'minimal-theory)))))
(defund s260-copy-engine-registers (prior fixed)
 (s260-port-values (s260-parked-engines) (svex-alist-eval (s260-instrumented-ports) (s260-driving-env prior 0 1 1 fixed))))
(defthmd s260-copy-engine-registers-on-each-rise
 (b* (((mv next pre post) (s260-instrumented-rise prior pins fixed)))
  (and (equal (s260-copy-engine-registers next fixed) (s260-port-values (s260-parked-engines) post))
       (implies (equal (car pins) 1) (equal (s260-port-values (s260-parked-engines) pre) (s260-copy-engine-registers prior fixed)))))
 :hints (("Goal" :use (s260-engine-carry-checked
     (:instance s260-register-carry-denotes (paths (s260-parked-engines)) (table (s260-instrumented-ports)) (next (car (s260-machine))) (rx (cadr pins)) (rst (car pins))
              (before (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
     (:instance s260-registers-ignore-serial-denotes (paths (s260-parked-engines)) (table (s260-instrumented-ports)) (before prior) (rx (cadr pins))))
   :in-theory (union-theories '(s260-copy-engine-registers s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-copy-hardware-agrees (prior tick limit token)
 (let ((fixed (s260-source-configuration)))
   (and (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit))
        (s260-copy-stage-agrees tick (s260-copy-registers prior fixed) token)
        (equal (s260-copy-engine-registers prior fixed) '(0 0))
        (s14-idle-transmitterp (s260-saved-transmitter prior fixed)))))
(defthmd s260-copy-guard-for-progress
 (b* ((fixed (s260-source-configuration)) ((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (unsigned-byte-p 3 age) (s260-copy-hardware-agrees prior age limit token)
                (equal (s260-pin "clear" pre) 0))
      (and (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 0 age 0))
           (equal (s260-pin "busy" pre) 1) (equal (s260-core-pin "fault" pre) 0) (equal (s260-core-pin "pc" pre) 0)
           (equal (s260-core-pin "age" pre) age) (equal (s260-port-values (s260-parked-engines) pre) '(0 0)))))
 :hints (("Goal" :use ((:instance s260-copy-control-from-saved-cursor (fixed (s260-source-configuration))) (:instance s260-copy-engine-registers-on-each-rise (fixed (s260-source-configuration)) (pins (list 1 rx))))
  :in-theory (union-theories '(s260-copy-hardware-agrees s260-copy-pin-lists cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-clocks-quiet
 (b* ((fixed (s260-source-configuration)) ((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (s260-copy-hardware-agrees prior age limit token) (equal (s260-pin "clear" pre) 0))
      (and (s260-zero-pins-p (s260-copy-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0))
       (equal (s260-copy-engine-registers next fixed) '(0 0)) (s14-idle-transmitterp (s260-saved-transmitter next fixed)) (equal (s260-pin "uart_tx" post) 1))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-guard-for-progress (:instance s260-copy-quiet-work-and-iterative-units (fixed (s260-source-configuration)))
      (:instance s260-copy-quiet-pin (path "respond") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))))
      (:instance s260-copy-engine-registers-on-each-rise (fixed (s260-source-configuration)) (pins (list 1 rx)))
      (:instance s260-released-idle-uart-without-request (fixed (s260-source-configuration))))
    :in-theory (union-theories '(s260-copy-hardware-agrees (:e s260-copy-quiet-path-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-write-observables
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (< 0 age) (unsigned-byte-p 9 token)
                (s260-copy-hardware-agrees prior age limit token) (equal (s260-pin "clear" pre) 0))
   (and (equal (s260-pin '("tape_ram" . "CEB") pre) 0) (equal (s260-core-pin "issue" pre) (if (eql age 2) 1 0))
        (equal (s260-core-pin "store" pre) (if (eql age 7) 1 0)) (implies (eql age 2) (equal (s260-core-pin "arg0" pre) token))
        (implies (eql age 7) (equal (s260-core-pin "token_q" post) token)))))
 :hints (("Goal" :cases ((eql age 2) (eql age 7)) :do-not '(preprocess)
   :use (s260-copy-guard-for-progress (:instance stories260k-rtl-copy-slot-routes-the-tape-word-to-issue-result-and-token-writeback (fixed (s260-source-configuration)))
      (:instance s260-copy-register-components (fixed (s260-source-configuration))))
   :in-theory (union-theories '(s260-copy-hardware-agrees s260-copy-stage-agrees s260-copy-values s260-copy-pin-lists s260-first-token-is-unsigned-in-register
      binary-append cons-equal endp atom (:e <) (:e eql) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-slot-instrumented-edge
 (b* ((fixed (s260-source-configuration)) ((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
   (implies (and (bitp rx) (unsigned-byte-p 3 age) (< 0 age) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token)
            (equal (s260-pin "clear" pre) 0) (s260-copy-hardware-agrees prior age limit token))
     (and (s260-copy-hardware-agrees next (1+ age) limit token)
          (equal (s260-observe-source-edge pre post edge (s260-copy-ghost owner token))
                 (list (list '((:uart-tx . 1)) (s260-copy-effects age owner token)) (s260-copy-ghost owner token))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-guard-for-progress s260-copy-clocks-quiet s260-copy-write-observables
       (:instance s260-parked-released-reset-pin (fixed (s260-source-configuration))) (:instance s260-observer-after-first-copy-fetch (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))))
       (:instance s260-copy-progress-on-released-pin (tick age) (p (list 1 rx))))
   :in-theory (union-theories '(s260-copy-hardware-agrees s260-same-service-state s260-same-command-contact (:e s260-original-name-p)
     (:e bitp) true-listp len (:e eql) (:e endp) (:e consp) (:e <) (:e equal) (:e binary-+) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

; The independent reference has an instruction following COPY, so this write
; cannot commit the STEP. Its transaction contains the value read at age zero.
(defund s260-copy-reference-slot (s age owner token)
 (and (consp (acl2::tp-get :plan s)) (consp (cdr (acl2::tp-get :plan s)))
      (equal (acl2::tp-get :owner s) owner) (equal (acl2::tp-get :index s) 0)
      (equal (acl2::tp-get :age s) age) (not (acl2::tp-get :tx s))
      (equal (acl2::tp-get :txn s) (list :copy (list (list '(:tape 0) token)) '(:token) token))))
(defthmd s260-copy-plan-has-a-following-instruction
 (implies (posp n) (consp (cdr (acl2::tp-plan 0 n))))
 :hints (("Goal" :expand ((acl2::tp-plan 0 n)) :in-theory (union-theories '(posp zp acl2::tp-position binary-append car-cons cdr-cons endp atom (:e consp)) (theory 'minimal-theory)))))
(defthmd s260-copy-engine-ticks
 (b* (((mv next effects commit) (acl2::tp-engine rom s)))
   (implies (and (unsigned-byte-p 3 age) (< 0 age) (s260-copy-reference-slot s age owner token))
     (and (not commit) (not (acl2::tp-get :tx next)) (equal (acl2::tp-get :rx next) (acl2::tp-get :rx s))
          (equal effects (s260-copy-effects age owner token))
          (implies (< age 7) (s260-copy-reference-slot next (1+ age) owner token)))))
 :hints (("Goal" :cases ((eql age 7) (eql age 2)) :do-not '(preprocess)
   :in-theory (union-theories '(s260-copy-reference-slot s260-copy-effects acl2::tp-engine s260-reference-get-after-set nfix natp zp
        unsigned-byte-p integer-range-p (:e expt) (:e <) (:e integerp) (:e eql) (:e member-equal) (:e acl2::tp-slot)
        nth mv-nth endp atom (:e consp) (:e zp) (:e equal) (:e unary--) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-receiving-a-bit-keeps-slot
 (implies (s260-copy-reference-slot s age owner token)
   (s260-copy-reference-slot (acl2::tp-set :partial partial (acl2::tp-set :rx regs s)) age owner token))
 :hints (("Goal" :in-theory (union-theories '(s260-copy-reference-slot s260-reference-get-after-set (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-copy-cycle-without-a-received-byte
 (implies (and (not (nth 6 (acl2::tp-get :rx s))) (not (acl2::tp-get :tx s)) (consp (acl2::tp-get :plan s)))
  (equal (acl2::tp-cycle (list 1 rx) edge rom s)
     (acl2::tp-engine rom (acl2::tp-set :partial (acl2::tp-get :partial s) (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-set s260-no-byte-keeps-prefix s260-packet-has-two-values
      mv-nth (:e acl2::tp-kind) (:e acl2::tp-token) (:e equal) (:e eql) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-copy-ticks
 (b* (((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (unsigned-byte-p 3 age) (< 0 age) (s260-copy-reference-slot s age owner token) (not (nth 6 (acl2::tp-get :rx s))))
     (and (not commit) (not (acl2::tp-get :tx next)) (equal (acl2::tp-get :rx next) (acl2::tp-rx rx (acl2::tp-get :rx s)))
          (equal effects (s260-copy-effects age owner token))
          (implies (< age 7) (s260-copy-reference-slot next (1+ age) owner token)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-cycle-without-a-received-byte
       (:instance s260-copy-receiving-a-bit-keeps-slot (partial (acl2::tp-get :partial s)) (regs (acl2::tp-rx rx (acl2::tp-get :rx s))))
       (:instance s260-copy-engine-ticks (s (acl2::tp-set :partial (acl2::tp-get :partial s) (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
    :in-theory (union-theories '(s260-copy-reference-slot s260-reference-get-after-set (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-first-engine-fetch-initializes-copy
 (b* (((mv next & &) (acl2::tp-engine rom s)))
  (implies (and (posp n) (unsigned-byte-p 9 token) (equal (car (acl2::tp-get :tape s)) token)
                (equal (acl2::tp-get :plan s) (acl2::tp-plan 0 n)) (equal (acl2::tp-get :index s) 0) (equal (acl2::tp-get :age s) 0)
                (not (acl2::tp-get :tx s)) (equal (acl2::tp-get :owner s) owner))
           (and (s260-copy-reference-slot next 1 owner token) (equal (acl2::tp-get :rx next) (acl2::tp-get :rx s)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-plan-has-a-following-instruction s260-first-reference-instruction-block
       (:instance s260-reference-first-copy-transaction (tape (acl2::tp-get :tape s)) (ram (acl2::tp-get :ram s))))
    :in-theory (union-theories '(s260-copy-reference-slot acl2::tp-engine s260-reference-get-after-set s260-reference-first-copy-transaction
       unsigned-byte-p integer-range-p ifix nth (:e acl2::tp-block) (:e acl2::tp-decode) (:e acl2::tp-slot) (:e nfix) (:e zp) (:e integerp)
       mv-nth (:e unary--) (:e binary-+) (:e eql) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-reference-fetch-initializes-copy
 (b* (((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
   (implies (and (posp n) (unsigned-byte-p 9 token) (equal (car (acl2::tp-get :tape s)) token)
             (equal (acl2::tp-get :plan s) (acl2::tp-plan 0 n)) (equal (acl2::tp-get :index s) 0) (equal (acl2::tp-get :age s) 0)
             (not (acl2::tp-get :tx s)) (equal (acl2::tp-get :owner s) owner) (not (nth 6 (acl2::tp-get :rx s))))
       (and (s260-copy-reference-slot next 1 owner token) (equal (acl2::tp-get :rx next) (acl2::tp-rx rx (acl2::tp-get :rx s))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-cycle-without-a-received-byte s260-first-reference-instruction-block
       (:instance s260-first-engine-fetch-initializes-copy (s (acl2::tp-set :partial (acl2::tp-get :partial s) (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
    :in-theory (union-theories '(s260-reference-get-after-set (:e equal)) (theory 'minimal-theory)))))

; Use the receiver timing bound to admit every released binary RX history.
; The external input may change on every edge.
(defund s260-copy-rx-agrees (prior s left)
 (let ((regs (s260-rx-reg-state prior (s260-source-configuration))))
    (and (s14-rxp regs) (equal (s14-rx-decode regs) (acl2::tp-get :rx s)) (<= left (s260-uart-lead regs)))))
(defthmd s260-copy-rx-window
 (b* ((fixed (s260-source-configuration)) ((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-copy-rx-agrees prior s left) (< 0 left))
     (and (not (nth 6 (acl2::tp-get :rx s))) (equal (s260-pin "clear" pre) 0)
          (implies (equal (acl2::tp-get :rx ref) (acl2::tp-rx rx (acl2::tp-get :rx s))) (s260-copy-rx-agrees next ref (1- left))))))
 :hints (("Goal" :do-not '(preprocess) :use (
      (:instance s260-spacing-for-a-typed-receiver (s (s260-rx-reg-state prior (s260-source-configuration))) (rst 1) (pin rx)) (:instance s260-reference-byte-requires-valid-register (regs (s260-rx-reg-state prior (s260-source-configuration))))
      (:instance s14-rx-step-correspondence (s (s260-rx-reg-state prior (s260-source-configuration))) (pin rx) (reset 1)) (:instance s260-physical-rx-step-on-release (fixed (s260-source-configuration)))
      (:instance s260-no-valid-rx-means-no-clear (fixed (s260-source-configuration))))
    :in-theory (union-theories '(s260-copy-rx-agrees s260-same-service-state s260-same-command-contact (:e s260-original-name-p) (:e bitp) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-copy-clocks-remaining
 (implies (and (unsigned-byte-p 3 age) (< 0 age))
   (and (< 0 (- 8 age)) (equal (- 8 (1+ age)) (1- (- 8 age)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))
(defthmd s260-copy-tick-together
 (b* ((fixed (s260-source-configuration)) (p (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior p fixed))
      ((mv ref effects commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (< 0 age) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token)
             (s260-copy-rx-agrees prior s (- 8 age)) (s260-copy-hardware-agrees prior age limit token) (s260-copy-reference-slot s age owner token))
     (and (s260-copy-rx-agrees next ref (- 8 (1+ age))) (s260-copy-hardware-agrees next (1+ age) limit token)
         (implies (< age 7) (s260-copy-reference-slot ref (1+ age) owner token))
         (not commit) (not (acl2::tp-get :tx ref)) (equal effects (s260-copy-effects age owner token))
         (equal (s260-observe-source-edge pre post edge (s260-copy-ghost owner token))
                 (list (list '((:uart-tx . 1)) effects) (s260-copy-ghost owner token))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-clocks-remaining s260-copy-slot-instrumented-edge s260-reference-copy-ticks
     (:instance s260-copy-rx-window (left (- 8 age)) (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
    :in-theory (theory 'minimal-theory))))
(defthmd s260-consume-matched-copy-edge
 (b* (((mv ref effects commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (not commit) (not (acl2::tp-get :tx ref)) (equal effects (s260-copy-effects age owner token)))
     (equal (acl2::tp-v2-matches (cons p pins) (cons (list '((:uart-tx . 1)) effects) records) edge rom s)
            (acl2::tp-v2-matches pins records (1+ edge) rom ref))))
 :hints (("Goal" :expand ((:free (r) (acl2::tp-v2-matches (cons p pins) (cons r records) edge rom s)))
    :in-theory (union-theories '(s260-copy-effects s260-records-match-their-own-effects true-listp len endp atom (:e true-listp) (:e len) (:e consp) (:e acl2::tp-tx-pin)
                   (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-copy-together-on-input
 (b* ((fixed (s260-source-configuration)) ((mv next pre post) (s260-instrumented-rise prior p fixed)) ((mv model effects commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (true-listp p) (equal (len p) 2) (eql (car p) 1) (bitp (cadr p)) (unsigned-byte-p 3 age) (< 0 age)
       (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token) (s260-copy-rx-agrees prior s (- 8 age))
       (s260-copy-hardware-agrees prior age limit token) (s260-copy-reference-slot s age owner token))
     (and (s260-copy-rx-agrees next model (- 8 (1+ age))) (s260-copy-hardware-agrees next (1+ age) limit token)
          (implies (< age 7) (s260-copy-reference-slot model (1+ age) owner token))
          (not commit) (not (acl2::tp-get :tx model)) (equal effects (s260-copy-effects age owner token))
          (equal (s260-observe-source-edge pre post edge (s260-copy-ghost owner token))
                 (list (list '((:uart-tx . 1)) effects) (s260-copy-ghost owner token))))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-copy-tick-together (rx (cadr p)))) :in-theory (union-theories '((:e bitp) (:e eql) eql) (theory 'minimal-theory)))))
(defthmd s260-v2-consume-one-copy-clock
 (b* ((fixed (s260-source-configuration)) ((mv next & &) (s260-instrumented-rise prior p fixed)) ((mv model & &) (acl2::tp-cycle p edge rom s)) (g (s260-copy-ghost owner token)))
  (implies (and (natp edge) (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (unsigned-byte-p 3 age) (< 0 age)
       (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token) (s260-copy-rx-agrees prior s (- 8 age))
       (s260-copy-hardware-agrees prior age limit token) (s260-copy-reference-slot s age owner token))
     (equal (acl2::tp-v2-matches (cons p pins) (s260-observed-trace (cons p pins) prior fixed edge g) edge rom s)
       (acl2::tp-v2-matches pins (s260-observed-trace pins next fixed (1+ edge) g) (1+ edge) rom model))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-together-on-input (:instance s260-consume-matched-copy-edge (records (s260-observed-trace pins (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration))) (s260-source-configuration) (1+ edge) (s260-copy-ghost owner token)))))
    :expand ((:free (prior fixed edge ghost) (s260-observed-trace (cons p pins) prior fixed edge ghost)))
    :in-theory (union-theories '(nfix natp eql mv-nth (:e zp) (:e binary-+) endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defun s260-copy-history-induct (pins prior age edge rom s)
 (if (endp pins) (list prior age edge s)
    (b* (((mv next & &) (s260-instrumented-rise prior (car pins) (s260-source-configuration))) ((mv ref & &) (acl2::tp-cycle (car pins) edge rom s)))
      (s260-copy-history-induct (cdr pins) next (1+ age) (1+ edge) rom ref))))
(defthmd s260-copy-nonempty-bounds
 (implies (and (posp age) (natp n) (<= (+ age (1+ n)) 8))
   (and (unsigned-byte-p 3 age) (< 0 age) (posp (1+ age)) (<= (+ (1+ age) n) 8) (implies (< 0 n) (< age 7))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp))))
(defthmd s260-positive-copy-tail-length (implies (consp xs) (< 0 (len xs))) :hints (("Goal" :expand ((len xs)))))
(defthmd s260-v2-over-copy-tail
 (b* ((fixed (s260-source-configuration)) (g (s260-copy-ghost owner token)))
  (implies (and (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (posp age) (natp edge) (<= (+ age (len pins)) 8)
       (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token) (s260-copy-rx-agrees prior s (- 8 age))
       (s260-copy-hardware-agrees prior age limit token) (implies (consp pins) (s260-copy-reference-slot s age owner token)))
    (acl2::tp-v2-matches pins (s260-observed-trace pins prior fixed edge g) edge rom s)))
 :hints (("Goal" :induct (s260-copy-history-induct pins prior age edge rom s)
    :in-theory (union-theories '(s260-copy-history-induct endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-copy-nonempty-bounds (n (len (cdr pins)))) (:instance s260-positive-copy-tail-length (xs (cdr pins)))
         (:instance s260-copy-together-on-input (p (car pins))) (:instance s260-v2-consume-one-copy-clock (p (car pins)) (pins (cdr pins))))
    :expand ((acl2::tp-pins-p pins) (s260-released-inputs-p pins) (len pins))
    :in-theory (union-theories '(natp posp (:type-prescription len) car-cdr-elim (:e bitp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((:free (prior fixed edge ghost) (s260-observed-trace pins prior fixed edge ghost))
                            (:free (records edge rom s) (acl2::tp-v2-matches pins records edge rom s)))
     :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

(defthmd s260-matched-serial-receiver-decodes
 (implies (s260-matched-serial-state prior fixed s g) (equal (s14-rx-decode (s260-rx-reg-state prior fixed)) (acl2::tp-get :rx s)))
 :hints (("Goal" :in-theory (union-theories '(s260-matched-serial-state s14-front-view s260-nonrunning-view s260-registers-in-saved-front cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-rx-window-at-launch
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx)) (s260-copy-rx-agrees (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 8))
 :hints (("Goal" :use (s260-receiver-lead-after-first-launch stories260k-rtl-first-accepted-step-enters-with-matched-serial-state
    (:instance s260-matched-serial-receiver-decodes (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (g nil)))
   :in-theory (union-theories '(s260-copy-rx-agrees (:e <)) (theory 'minimal-theory)))))
(defthmd s260-copy-launch-clock-is-quiet
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx))
  (and (equal (s260-pin "clear" (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration)))) 0) (not (nth 6 (acl2::tp-get :rx (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
       (s260-binding-agrees-p (s260-first-fetch-bits) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))))
       (s260-binding-agrees-p (s260-fetch-with-stopped-engines) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))))
       (s14-idle-transmitterp (s260-saved-transmitter (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-rx-window-at-launch s260-first-launch-context-from-reset
   (:instance s260-copy-rx-window (left 8) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (rx fetch-rx))
   (:instance s260-engines-and-cursor-after-launch (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
   (:instance s260-tx-idle-at-first-launch (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
   (:instance s260-accepted-launch-establishes-first-cursor (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil))))
  :in-theory (union-theories '((:e <) (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-copy-hardware-after-first-fetch
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx)) (s260-copy-hardware-agrees (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration))) 1 (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-launch-clock-is-quiet s260-fetched-token-begins-copy
    (:instance s260-first-read-sampled-fields (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (rx fetch-rx) (fixed (s260-source-configuration)))
    (:instance s260-released-idle-uart-without-request (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (rx fetch-rx) (fixed (s260-source-configuration)))
    (:instance s260-no-iterative-launch-at-first-read (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (rx fetch-rx) (fixed (s260-source-configuration)))
    (:instance s260-copy-engine-registers-on-each-rise (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (pins (list 1 fetch-rx)) (fixed (s260-source-configuration))))
  :in-theory (union-theories '(s260-copy-hardware-agrees s260-bit-pins-are-four-state car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-reference-after-first-fetch
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx))
    (and (s260-copy-reference-slot (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))) 1 (1+ (len history)) (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (s260-copy-rx-agrees (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration))) (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))) 7)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-rx-window-at-launch s260-first-launch-context-from-reset s260-first-launch-after-reset-has-no-cached-tokens
    s260-copy-launch-clock-is-quiet s260-first-command-token-fits
    (:instance s260-copy-rx-window (left 8) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (rx fetch-rx) (ref (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
    (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
    (:instance s260-reference-at-launch-is-quiet (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
    (:instance s260-reference-launch-tape-and-serial-prefix (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
    (:instance s260-launched-reference-plan (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
    (:instance s260-first-reference-fetch-initializes-copy (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history)))) (rx fetch-rx) (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (owner (1+ (len history))) (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
   :in-theory (union-theories '(s260-command-invariant s260-reference-coordinate nfix natp posp (:type-prescription len) (:e <) (:e binary-+) (:e nfix) (:e cons) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))

; Include the command and launch history in the released V2 predicate.
(defthm stories260k-rtl-the-first-copy-instruction-satisfies-v2-on-every-prefix
 (b* ((seq (append history (cons (list 1 rx) (cons (list 1 fetch-rx) tail)))) (records (s260-observed-from-reset seq powerup)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p tail) (s260-released-inputs-p tail) (<= (len tail) 7))
     (and (equal (car records) '(((:uart-tx . 1)) ((:reset)))) (acl2::tp-v2-matches seq (cdr records) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-command-token-fits s260-copy-hardware-after-first-fetch s260-copy-reference-after-first-fetch
    (:instance s260-v2-over-copy-tail (age 1) (pins tail) (prior (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))) (edge (1+ (1+ (1+ (len history)))))
      (owner (1+ (len history))) (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
    (:instance s260-first-fetch-continues-with-matched-reads (launch-rx rx) (suffix tail))
    (:instance stories260k-rtl-v2-after-the-first-accepted-step-continues-with-its-physical-owner (suffix (cons (list 1 fetch-rx) tail))))
    :in-theory (union-theories '(s260-copy-ghost natp (:e posp) (:e binary-+) (:e unary--) (:e <) (:type-prescription len)) (theory 'minimal-theory)))) :rule-classes nil)
(defthm stories260k-rtl-raw-board-history-through-the-first-copy-instruction-satisfies-v2
 (b* ((pins (s260-expected-service-pins rows 0 0)))
  (implies (and (consp rows) (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock) (equal (cdr pins) (append history (cons (list 1 rx) (cons (list 1 fetch-rx) tail))))
                (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p tail) (s260-released-inputs-p tail) (<= (len tail) 7))
      (acl2::tp-v2-matches pins (s260-observed-board-trace rows fall-first before-button before-lock powerup) 0 rom state0)))
 :hints (("Goal" :use (stories260k-rtl-board-v2-on-any-history-reduces-to-its-post-reset-suffix
       stories260k-rtl-the-first-copy-instruction-satisfies-v2-on-every-prefix) :in-theory (theory 'minimal-theory))) :rule-classes nil)
