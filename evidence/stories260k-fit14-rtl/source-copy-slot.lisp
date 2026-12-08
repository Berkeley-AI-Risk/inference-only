(in-package "SV")

(include-book "source-clear-recovery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-opening-clocks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-first-read" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

; Compare the actual pre- and post-edge data, including four-state values.
(defun s260-word-pair-tests (xs ys)
 (cond ((endp xs) (if (endp ys) -1 0)) ((endp ys) 0)
       (t (svex-call 'bitand (list (svex-call '=== (list (car xs) (car ys))) (s260-word-pair-tests (cdr xs) (cdr ys)))))))
(defthmd s260-case-equality-denotes
 (equal (svex-eval (svex-call '=== (list x y)) env) (if (equal (svex-eval x env) (svex-eval y env)) -1 0))
 :hints (("Goal" :in-theory (e/d (svex-apply 4vec-=== 2vec) (svex-eval svexlist-eval)))))
(defthmd s260-case-equality-and-tail
 (implies (equal (svex-eval tail env) (if yes -1 0))
   (equal (svex-eval (svex-call 'bitand (list (svex-call '=== (list x y)) tail)) env)
          (if (and (equal (svex-eval x env) (svex-eval y env)) yes) -1 0)))
 :hints (("Goal" :cases (yes (equal (svex-eval x env) (svex-eval y env))) :in-theory (e/d (s260-case-equality-denotes svex-apply) (svex-eval svexlist-eval 4vec-=== 4vec-bitand)))))
(defthmd s260-word-pair-tests-denote
 (equal (svex-eval (s260-word-pair-tests xs ys) env) (if (equal (svexlist-eval xs env) (svexlist-eval ys env)) -1 0))
 :hints (("Goal" :induct (s260-word-pair-tests xs ys)
   :expand ((svexlist-eval xs env) (svexlist-eval ys env) (s260-word-pair-tests xs ys))
   :in-theory (union-theories '(s260-word-pair-tests s260-case-equality-and-tail s260-literal-word-evaluates s260-equal-exact-word-list
           integerp (:e svex-eval) (:e integerp) (:e equal) cons-equal endp atom car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/4" :use ((:instance s260-case-equality-and-tail (x (car xs)) (y (car ys))
     (tail (s260-word-pair-tests (cdr xs) (cdr ys))) (yes (equal (svexlist-eval (cdr xs) env) (svexlist-eval (cdr ys) env)))))
    :expand ((svexlist-eval xs env) (svexlist-eval ys env) (s260-word-pair-tests xs ys))
    :in-theory (union-theories '(s260-equal-exact-word-list endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-transfer-claim (contacts words xs ys)
 (svex-call '? (list (s260-exact-word-tests contacts words) (s260-word-pair-tests xs ys) -1)))
(defthmd s260-transfer-claim-denotes
 (implies (and (integer-listp words) (equal (svex-eval (s260-transfer-claim contacts words xs ys) env) -1)
               (equal (svexlist-eval contacts env) words))
    (equal (svexlist-eval xs env) (svexlist-eval ys env)))
 :hints (("Goal" :in-theory (e/d (s260-transfer-claim s260-exact-word-tests-denote s260-word-pair-tests-denote s260-literal-word-evaluates svex-apply)
                         (svex-eval svexlist-eval 4vec-?)))))
(defund s260-edge-contact-exprs (low high table next)
 (s260-specialize-expressions (append (s260-port-rhses low table) (s260-raised-expressions (s260-port-rhses high table) next)) '(("clk" . 0) ("rst_n" . 1))))
(defthmd s260-edge-contact-exprs-denote
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed)) (lo (s260-driving-env prior 0 1 rx fixed))
      (table (s260-instrumented-ports)) (next (car (s260-machine))))
  (implies (and (bitp rx) (s260-projected-paths-known-p low table) (s260-projected-paths-known-p high table))
     (equal (svexlist-eval (s260-edge-contact-exprs low high table next) lo)
            (append (s260-port-values low pre) (s260-port-values high post)))))
 :hints (("Goal" :use ((:instance s260-driving-released-low-clock (before prior)))
  :in-theory (union-theories '(s260-edge-contact-exprs s260-specialized-expressions-denote s260-raised-expressions-denote
     s260-projected-expressions-denote svexlist-eval-of-append s260-instrumented-rise (:e 4vec-p) s260-bit-pins-are-four-state mv-nth (:e zp) car-cons cdr-cons)
    (theory 'minimal-theory)))))

(defconst *s260-copy-control-ports* '("busy" ("core" . "fault") ("core" . "pc") ("core" . "age") "clear"))
(defconst *s260-copy-input-ports* '(("core" . "tape_data") ("core" . "simple_value") ("core" . "token_q")))
(defconst *s260-copy-usages* '(("tape_ram" . "CEB") ("core" . "issue") ("core" . "store") ("core" . "arg0") ("core" . "result")))
(defconst *s260-copy-updates* '(("core" . "simple_value") ("core" . "token_q")))
(defund s260-copy-observables (low high)
 (s260-edge-contact-exprs low high (s260-instrumented-ports) (car (s260-machine))))
(defund s260-copy-expected-equations (age values)
 (b* (((list tape result token) values))
   (list (if (eql age 0) 1 0) (if (eql age 2) 1 0) (if (eql age 7) 1 0) tape result
         (if (eql age 2) tape result) (if (eql age 7) (svex-call 'concat (list 10 result 0)) token))))
(defund s260-copy-transfer-formula (age)
 (svex-rewrite-top (s260-transfer-claim (s260-copy-observables *s260-copy-control-ports* nil) (list 1 0 0 age 0)
          (s260-copy-observables *s260-copy-usages* *s260-copy-updates*)
          (s260-copy-expected-equations age (s260-copy-observables *s260-copy-input-ports* nil)))))

; Generate and locally check one LRAT certificate per slot age. The certifying
; process derives each CNF from the original source transition and probes.
(defun s260-copy-age-events (n)
 (if (zp n) nil
   (b* ((i (1- n)) (cert (acl2::packn-pos (list '*s260-copy-proof- i '*) 's260-copy-age-events))
        (thm (acl2::packn-pos (list 's260-copy-age- i '-evaluates) 's260-copy-age-events)))
     (list* `(local (make-event (s260-lrat-equality-event ',cert (s260-copy-transfer-formula ,i) -1)))
            `(local (defthmd ,thm (equal (svex-eval (s260-copy-transfer-formula ,i) env) -1)
               :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-copy-transfer-formula ,i)) (b -1) (proof ,cert)))
                   :in-theory (union-theories '((:e s260-copy-transfer-formula) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp))
                                (theory 'minimal-theory))))))
             (s260-copy-age-events i)))))
(make-event (cons 'progn (s260-copy-age-events 8)))
(defthmd s260-copy-eight-ages (implies (unsigned-byte-p 3 age) (or (equal age 0) (equal age 1) (equal age 2) (equal age 3) (equal age 4) (equal age 5) (equal age 6) (equal age 7)))
  :hints (("Goal" :cases ((< age 1) (< age 2) (< age 3) (< age 4) (< age 5) (< age 6) (< age 7)) :in-theory (enable unsigned-byte-p integer-range-p))))
(defthmd s260-copy-equality-under-its-age
 (implies (unsigned-byte-p 3 age) (equal (svex-eval (s260-copy-transfer-formula age) env) -1))
 :hints (("Goal" :use (s260-copy-eight-ages s260-copy-age-0-evaluates s260-copy-age-1-evaluates s260-copy-age-2-evaluates s260-copy-age-3-evaluates s260-copy-age-4-evaluates s260-copy-age-5-evaluates s260-copy-age-6-evaluates s260-copy-age-7-evaluates) :in-theory (theory 'minimal-theory))))

(defund s260-copy-values (age tape result token)
 (list (if (eql age 0) 1 0) (if (eql age 2) 1 0) (if (eql age 7) 1 0) tape result
       (if (eql age 2) tape result) (if (eql age 7) (4vec-concat 10 result 0) token)))
(defthmd s260-copy-expected-denotes
 (equal (svexlist-eval (s260-copy-expected-equations age vals) env)
    (s260-copy-values age (svex-eval (car vals) env) (svex-eval (cadr vals) env) (svex-eval (caddr vals) env)))
 :hints (("Goal" :cases ((eql age 0) (eql age 2) (eql age 7))
     :in-theory (e/d (s260-copy-expected-equations s260-copy-values svexlist-eval svex-apply)
                     (svex-eval 4vec-concat)))))
(defthmd s260-eval-ports-at-three-inputs
 (implies (and (equal (len xs) 3) (equal (svexlist-eval xs env) (list a b c)))
    (and (equal (svex-eval (car xs) env) a) (equal (svex-eval (cadr xs) env) b) (equal (svex-eval (caddr xs) env) c)))
 :hints (("Goal" :expand ((len xs) (len (cdr xs)) (len (cddr xs)) (svexlist-eval xs env) (svexlist-eval (cdr xs) env) (svexlist-eval (cddr xs) env))
  :in-theory (e/d (cons-equal) (svex-eval svexlist-eval len)))))
(defthmd s260-copy-ports-have-names
 (let ((table (s260-instrumented-ports)))
   (and (s260-projected-paths-known-p *s260-copy-control-ports* table) (s260-projected-paths-known-p nil table)
        (s260-projected-paths-known-p *s260-copy-input-ports* table) (s260-projected-paths-known-p *s260-copy-usages* table)
        (s260-projected-paths-known-p *s260-copy-updates* table) (equal (len (s260-copy-observables *s260-copy-input-ports* nil)) 3)
        (s260-high-regs-preserved-p *s260-copy-input-ports* table (car (s260-machine))) (s260-low-regs-ignore-rx-p *s260-copy-input-ports* table)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-machine) (:e car) (:e s260-projected-paths-known-p) (:e s260-copy-observables)
     (:e len) (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p)) (theory 'minimal-theory)))))
(defthmd s260-copy-pin-lists
 (and (equal (s260-port-values *s260-copy-control-ports* snap) (list (s260-pin "busy" snap) (s260-core-pin "fault" snap) (s260-core-pin "pc" snap) (s260-core-pin "age" snap) (s260-pin "clear" snap)))
      (equal (s260-port-values *s260-copy-input-ports* snap) (list (s260-core-pin "tape_data" snap) (s260-core-pin "simple_value" snap) (s260-core-pin "token_q" snap)))
      (equal (s260-port-values *s260-copy-usages* snap) (list (s260-pin '("tape_ram" . "CEB") snap) (s260-core-pin "issue" snap) (s260-core-pin "store" snap)
                  (s260-core-pin "arg0" snap) (s260-core-pin "result" snap)))
      (equal (s260-port-values *s260-copy-updates* snap) (list (s260-core-pin "simple_value" snap) (s260-core-pin "token_q" snap))))
 :hints (("Goal" :in-theory (enable s260-core-pin s260-pin s260-port-values))))
(defthmd s260-copy-contact-exprs-aligned
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed)) (lo (s260-driving-env prior 0 1 rx fixed)))
   (implies (bitp rx)
     (and (equal (svexlist-eval (s260-copy-observables *s260-copy-control-ports* nil) lo) (s260-port-values *s260-copy-control-ports* pre))
          (equal (svexlist-eval (s260-copy-observables *s260-copy-input-ports* nil) lo) (s260-port-values *s260-copy-input-ports* pre))
          (equal (svexlist-eval (s260-copy-observables *s260-copy-usages* *s260-copy-updates*) lo)
                 (append (s260-port-values *s260-copy-usages* pre) (s260-port-values *s260-copy-updates* post))))))
 :hints (("Goal" :use (s260-copy-ports-have-names (:instance s260-edge-contact-exprs-denote (low *s260-copy-control-ports*) (high nil))
          (:instance s260-edge-contact-exprs-denote (low *s260-copy-input-ports*) (high nil)) (:instance s260-edge-contact-exprs-denote (low *s260-copy-usages*) (high *s260-copy-updates*)))
     :in-theory (union-theories '(s260-copy-observables s260-copy-pin-lists s260-port-values binary-append (:e consp) (:e atom) endp atom car-cons cdr-cons)
          (theory 'minimal-theory)))))
(defthmd s260-numeric-copy-input-words (implies (unsigned-byte-p 3 age) (integer-listp (list 1 0 0 age 0))))
(defthm stories260k-rtl-copy-slot-routes-the-tape-word-to-issue-result-and-token-writeback
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed))
      (tape (s260-core-pin "tape_data" pre)) (result (s260-core-pin "simple_value" pre)) (token (s260-core-pin "token_q" pre)))
   (implies (and (bitp rx) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 0 age 0)))
     (equal (append (s260-port-values *s260-copy-usages* pre) (s260-port-values *s260-copy-updates* post)) (s260-copy-values age tape result token))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-contact-exprs-aligned s260-numeric-copy-input-words s260-copy-ports-have-names
      (:instance s260-copy-equality-under-its-age (env (s260-driving-env prior 0 1 rx fixed)))
      (:instance s260-transfer-claim-denotes (contacts (s260-copy-observables *s260-copy-control-ports* nil)) (words (list 1 0 0 age 0))
        (xs (s260-copy-observables *s260-copy-usages* *s260-copy-updates*)) (ys (s260-copy-expected-equations age (s260-copy-observables *s260-copy-input-ports* nil)))
        (env (s260-driving-env prior 0 1 rx fixed)))
      (:instance s260-eval-ports-at-three-inputs (xs (s260-copy-observables *s260-copy-input-ports* nil)) (env (s260-driving-env prior 0 1 rx fixed))
       (a (s260-core-pin "tape_data" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "simple_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
       (c (s260-core-pin "token_q" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
     :in-theory (union-theories '(s260-copy-transfer-formula svex-rewrite-top-correct s260-copy-expected-denotes s260-copy-pin-lists) (theory 'minimal-theory)))) :rule-classes nil)

(defund s260-copy-registers (prior fixed)
 (s260-port-values *s260-copy-input-ports* (svex-alist-eval (s260-instrumented-ports) (s260-driving-env prior 0 1 1 fixed))))
(defthmd s260-copy-registers-on-each-rise
 (b* (((mv next pre post) (s260-instrumented-rise prior pins fixed)))
  (and (equal (s260-copy-registers next fixed) (s260-port-values *s260-copy-input-ports* post))
       (implies (equal (car pins) 1) (equal (s260-port-values *s260-copy-input-ports* pre) (s260-copy-registers prior fixed)))))
 :hints (("Goal" :use (s260-copy-ports-have-names
     (:instance s260-register-carry-denotes (paths *s260-copy-input-ports*) (table (s260-instrumented-ports)) (next (car (s260-machine))) (rx (cadr pins)) (rst (car pins))
              (before (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
     (:instance s260-registers-ignore-serial-denotes (paths *s260-copy-input-ports*) (table (s260-instrumented-ports)) (before prior) (rx (cadr pins))))
   :in-theory (union-theories '(s260-copy-registers s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-bypass-expression-denotes
 (equal (svexlist-eval '((concat 9 "q" 0)) (pairlis$ '("q") (s260-port-values '(("tape_ram" . "bp_reg_sync")) pre)))
        (list (4vec-concat 9 (s260-pin '("tape_ram" . "bp_reg_sync") pre) 0)))
 :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-apply s260-port-values s260-pin svex-env-lookup pairlis$))))
(defthmd s260-bypass-one-output
 (equal (s260-port-values '(("core" . "tape_data")) pre) (list (s260-core-pin "tape_data" pre)))
 :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin))))
(defthmd s260-tape-bypass-port-at-low-clock
 (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-instrumented-rise prior p fixed))))
  (equal (s260-core-pin "tape_data" pre) (4vec-concat 9 (s260-pin '("tape_ram" . "bp_reg_sync") pre) 0)))
 :hints (("Goal" :use ((:instance s260-driving-released-low-clock (before prior))
       (:instance s260-projected-circuit-denotes (outputs '(("core" . "tape_data"))) (inputs '(("tape_ram" . "bp_reg_sync"))) (locals '("q")) (exprs '((concat 9 "q" 0)))
       (table (s260-instrumented-ports)) (pins '(("clk" . 0) ("rst_n" . 1))) (env (s260-driving-env prior 0 1 rx fixed))))
   :in-theory (union-theories '(s260-instrumented-rise s260-bypass-expression-denotes s260-bypass-one-output
      (:e s260-instrumented-ports) (:e s260-projected-circuit-okp) mv-nth (:e zp) car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))
(defthmd s260-tape-output-holds-without-read
 (b* ((fixed (s260-source-configuration)) (p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed)))
  (implies (and (bitp rx) (equal (s260-pin '("tape_ram" . "CEB") pre) 0))
      (equal (s260-core-pin "tape_data" post) (s260-core-pin "tape_data" pre))))
 :hints (("Goal" :use ((:instance stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read (pins (list 1 rx)))
                 (:instance s260-tape-bypass-port-at-low-clock (fixed (s260-source-configuration))))
     :in-theory (union-theories '(s260-core-pin (:e 4vec-p) (:e bitp) (:e equal) s260-bit-pins-are-four-state car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-copy-control-is-the-cursor-prefix
 (let ((q (s260-port-values (s260-cursor-outputs t) snap)))
    (implies (equal (s260-pin "busy" snap) (s260-core-pin "busy" snap))
      (equal (s260-port-values *s260-copy-control-ports* snap)
        (list (car q) (cadr q) (caddr q) (cadddr q) (s260-pin "clear" snap)))))
 :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin s260-cursor-outputs))))
(defthmd s260-busy-alias-on-the-low-phase
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (equal (s260-pin "busy" pre) (s260-core-pin "busy" pre)))
 :hints (("Goal" :in-theory (union-theories '(s260-core-pin s260-busy-alias-after-evaluation s260-instrumented-rise mv-nth (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-eight-cursor-fields
 (implies (unsigned-byte-p 3 age) (equal (s260-opening-cursor age limit) (list 1 0 0 age 0 0 0 0 0 limit)))
 :hints (("Goal" :use (s260-copy-eight-ages) :in-theory (union-theories '(s260-opening-cursor (:e nfix) (:e ash) (:e loghead) (:e equal) (:e eql) (:e zp) (:e <)) (theory 'minimal-theory)))))
(defthmd s260-copy-control-from-saved-cursor
 (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-instrumented-rise prior p fixed))))
  (implies (and (unsigned-byte-p 3 age) (equal (s260-saved-cursor prior fixed) (s260-opening-cursor age limit))
                (equal (s260-pin "clear" pre) 0))
    (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 0 age 0))))
 :hints (("Goal" :use (s260-first-eight-cursor-fields (:instance s260-copy-control-is-the-cursor-prefix (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
         (:instance s260-busy-alias-on-the-low-phase (pins (list 1 rx))) (:instance s260-carry-source-cursor (pins (list 1 rx)))
         (:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t)) (pins (list 1 rx))))
   :in-theory (union-theories '((:e s260-cursor-outputs) (:e s260-projected-paths-known-p) (:e s260-machine) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-three-register-projections
 (implies (equal (list a b c) regs)
   (and (equal (car regs) a) (equal (cadr regs) b) (equal (caddr regs) c)))
 :hints (("Goal" :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-register-components
 (b* ((p (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior p fixed)) (old (s260-copy-registers prior fixed)) (new (s260-copy-registers next fixed)))
   (and (equal (car old) (s260-core-pin "tape_data" pre)) (equal (cadr old) (s260-core-pin "simple_value" pre)) (equal (caddr old) (s260-core-pin "token_q" pre))
       (equal (car new) (s260-core-pin "tape_data" post)) (equal (cadr new) (s260-core-pin "simple_value" post)) (equal (caddr new) (s260-core-pin "token_q" post))))
 :hints (("Goal" :use ((:instance s260-copy-registers-on-each-rise (pins (list 1 rx)))
   (:instance s260-three-register-projections (regs (s260-copy-registers prior fixed)) (a (s260-core-pin "tape_data" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "simple_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "token_q" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
   (:instance s260-three-register-projections (regs (s260-copy-registers (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed)) (a (s260-core-pin "tape_data" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "simple_value" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "token_q" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))))
  :in-theory (union-theories '(s260-copy-pin-lists car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-step-preserves-or-installs-words
 (b* ((fixed (s260-source-configuration)) (p (list 1 rx)) ((mv next pre &) (s260-instrumented-rise prior p fixed))
      (old (s260-copy-registers prior fixed)) (new (s260-copy-registers next fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (equal (s260-saved-cursor prior fixed) (s260-opening-cursor age limit)) (equal (s260-pin "clear" pre) 0))
    (and (implies (not (eql age 0)) (equal (car new) (car old)))
         (equal (cadr new) (if (eql age 2) (car old) (cadr old)))
         (equal (caddr new) (if (eql age 7) (4vec-concat 10 (cadr old) 0) (caddr old)))
         (equal (s260-core-pin "arg0" pre) (car old))
         (equal (s260-core-pin "issue" pre) (if (eql age 2) 1 0))
         (equal (s260-core-pin "store" pre) (if (eql age 7) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-copy-control-from-saved-cursor (fixed (s260-source-configuration)))
         (:instance stories260k-rtl-copy-slot-routes-the-tape-word-to-issue-result-and-token-writeback (fixed (s260-source-configuration)))
         (:instance s260-copy-register-components (fixed (s260-source-configuration))) s260-tape-output-holds-without-read)
   :in-theory (union-theories '(s260-copy-values s260-copy-pin-lists binary-append cons-equal endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-token-is-unsigned-in-register
 (implies (unsigned-byte-p 9 token) (equal (4vec-concat 10 token 0) token))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec 2vec->val 2vec-p 4vec))))
; At clock 1 the tape register has the fetched word. Clock 3 latches the
; result after issue at age 2. Clock 8 writes that result to token_q.
(defund s260-copy-stage-agrees (tick regs token)
 (and (implies (< 0 tick) (equal (car regs) token)) (implies (< 2 tick) (equal (cadr regs) token))
      (implies (equal tick 8) (equal (caddr regs) token))))
(defthmd s260-copy-stage-advances
 (implies (and (unsigned-byte-p 3 age) (< 0 age) (unsigned-byte-p 9 token) (s260-copy-stage-agrees age old token)
        (equal (car new) (car old)) (equal (cadr new) (if (equal age 2) (car old) (cadr old)))
        (equal (caddr new) (if (equal age 7) (4vec-concat 10 (cadr old) 0) (caddr old))))
     (s260-copy-stage-agrees (1+ age) new token))
 :hints (("Goal" :use (s260-copy-eight-ages) :in-theory (enable s260-copy-stage-agrees s260-first-token-is-unsigned-in-register))))

(defthmd s260-copy-progress-on-released-pin
 (b* ((fixed (s260-source-configuration)) ((mv next pre &) (s260-service-rise prior p fixed)))
   (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
         (unsigned-byte-p 3 tick) (< 0 tick) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token)
         (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit)) (equal (s260-pin "clear" pre) 0)
         (s260-copy-stage-agrees tick (s260-copy-registers prior fixed) token))
     (and (s260-copy-stage-agrees (1+ tick) (s260-copy-registers next fixed) token)
          (equal (s260-saved-cursor next fixed) (s260-opening-cursor (1+ tick) limit)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-binary-pin-is-a-pair
   (:instance s260-copy-step-preserves-or-installs-words (age tick) (rx (cadr p)))
   (:instance s260-copy-stage-advances (age tick) (old (s260-copy-registers prior (s260-source-configuration))) (new (s260-copy-registers (mv-nth 0 (s260-service-rise prior p (s260-source-configuration))) (s260-source-configuration))))
   (:instance s260-released-pin-opening-step (fixed (s260-source-configuration))))
   :in-theory (union-theories '(s260-same-service-state s260-same-command-contact (:e s260-original-name-p) (:e bitp) unsigned-byte-p integer-range-p natp (:e expt) (:e eql) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-tail-lengths
 (implies (and (posp tick) (natp k) (<= (+ tick (+ 1 k)) 8))
   (and (unsigned-byte-p 3 tick) (< 0 tick) (posp (1+ tick)) (equal (+ (1+ tick) k) (+ tick (+ 1 k)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp))))
(defthmd s260-stored-token-through-copy-tail
 (b* ((fixed (s260-source-configuration)) (after (s260-state-after-pins pins prior fixed)))
  (implies (and (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed)
        (posp tick) (<= (+ tick (len pins)) 8) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token)
        (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit))
        (s260-copy-stage-agrees tick (s260-copy-registers prior fixed) token))
     (s260-copy-stage-agrees (+ tick (len pins)) (s260-copy-registers after fixed) token)))
 :hints (("Goal" :induct (s260-opening-induct pins prior (s260-source-configuration) tick)
     :in-theory (union-theories '(s260-opening-induct s260-state-after-pins s260-released-before-clear-p acl2::tp-pins-p s260-same-service-state len endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-copy-progress-on-released-pin (p (car pins))) (:instance s260-copy-tail-lengths (k (len (cdr pins)))))
     :expand ((acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior (s260-source-configuration)) (len pins) (s260-state-after-pins pins prior (s260-source-configuration)))
     :in-theory (union-theories '(s260-same-service-state nfix posp natp (:type-prescription len) endp atom car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((len pins) (s260-state-after-pins pins prior (s260-source-configuration)))
     :in-theory (union-theories '(endp atom posp natp unicity-of-0 commutativity-of-+ fix) (theory 'minimal-theory)))))

(defthmd s260-positive-list-has-unsigned-first-token
 (implies (and (acl2::unsigned-byte-listp 9 tape) (< 0 (len tape))) (unsigned-byte-p 9 (car tape)))
 :hints (("Goal" :expand ((acl2::unsigned-byte-listp 9 tape) (len tape)))))
(defthmd s260-first-command-token-fits
 (b* ((ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (tape (acl2::tp-get :tape ref)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions ref)) 1))
      (and (unsigned-byte-p 9 (car tape)) (unsigned-byte-p 7 (1- (len tape))))))
 :hints (("Goal" :use (s260-first-launch-context-from-reset s260-reset-establishes-command-invariant
     (:instance s260-reference-tape-width-under-command-prefix (pins history) (s (acl2::tp-reset)) (edge 1) (g nil) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)))
     (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (:instance s260-positive-list-has-unsigned-first-token (tape (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))
     (:instance s260-last-position-width (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
   :in-theory (union-theories '(s260-command-invariant (:e acl2::unsigned-byte-listp) (:e acl2::tp-get) (:e acl2::tp-reset) posp (:type-prescription len)) (theory 'minimal-theory)))))
(defthmd s260-valid-first-clock-plus-tail
 (implies (and (bitp fetch-rx) (acl2::tp-pins-p tail) (s260-released-inputs-p tail))
   (let ((seq (cons (list 1 fetch-rx) tail)))
     (and (acl2::tp-pins-p seq) (s260-released-inputs-p seq) (equal (len seq) (1+ (len tail))))))
 :hints (("Goal" :expand ((acl2::tp-pins-p (cons (list 1 fetch-rx) tail)) (s260-released-inputs-p (cons (list 1 fetch-rx) tail)) (len (cons (list 1 fetch-rx) tail)))
  :in-theory (enable true-listp len))))
(defthmd s260-copy-tail-receives-no-clear
 (b* ((fixed (s260-source-configuration)) (launched (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (p (list 1 fetch-rx)) ((mv after pre &) (s260-service-rise launched p fixed)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1)
          (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p tail) (s260-released-inputs-p tail) (<= (len tail) 7))
      (and (equal (s260-pin "clear" pre) 0) (s260-released-before-clear-p tail after fixed))))
 :hints (("Goal" :use (s260-receiver-lead-after-first-launch s260-valid-first-clock-plus-tail
       (:instance s260-enough-time-before-next-byte (pins (cons (list 1 fetch-rx) tail)) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))))
   :expand ((:free (prior fixed) (s260-released-before-clear-p (cons (list 1 fetch-rx) tail) prior fixed)))
   :in-theory (union-theories '(s260-same-service-state (:type-prescription len) (:e bitp) (:e consp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-fetched-token-begins-copy
 (b* ((fixed (s260-source-configuration)) (tape (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (token (car tape)) (limit (1- (len tape)))
      (launched (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (p (list 1 fetch-rx)) ((mv after pre &) (s260-instrumented-rise launched p fixed)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1)
             (bitp rx) (bitp fetch-rx) (equal (s260-pin "clear" pre) 0))
     (and (s260-copy-stage-agrees 1 (s260-copy-registers after fixed) token)
          (equal (s260-saved-cursor after fixed) (s260-opening-cursor 1 limit)))))
 :hints (("Goal" :use (s260-first-command-token-fits
      (:instance stories260k-rtl-first-accepted-step-fetches-the-first-token-from-the-physical-tape (launch-rx rx))
      stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
      (:instance s260-copy-register-components (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (rx fetch-rx) (fixed (s260-source-configuration)))
      (:instance s260-one-opening-clock-from-the-source (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (rx fetch-rx) (fixed (s260-source-configuration)) (tick 0) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
    :in-theory (union-theories '(s260-copy-stage-agrees s260-opening-cursor-at-zero s260-core-pin
     s260-same-service-state s260-same-command-contact (:e s260-original-name-p) (:e unsigned-byte-p) (:e <) (:e equal) (:e binary-+) (:e eql))
      (theory 'minimal-theory)))))
(defthm stories260k-rtl-first-copy-instruction-stores-the-first-appended-token-in-the-core
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (token (car (acl2::tp-get :tape ref))) (launched (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))))
      ((mv fetched & &) (s260-instrumented-rise launched (list 1 fetch-rx) fixed))
      (final (s260-state-after-pins tail fetched fixed)) (regs (s260-copy-registers final fixed)) (clocks (1+ (len tail))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions ref)) 1)
        (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p tail) (s260-released-inputs-p tail) (<= clocks 8))
     (and (equal (car regs) token) (implies (<= 3 clocks) (equal (cadr regs) token))
          (implies (equal clocks 8) (equal (caddr regs) token)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-command-token-fits s260-copy-tail-receives-no-clear s260-fetched-token-begins-copy
      (:instance s260-stored-token-through-copy-tail (pins tail) (prior (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration)))) (tick 1) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))) (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
    :in-theory (union-theories '(s260-copy-stage-agrees s260-same-service-state s260-same-command-contact
      (:e s260-original-name-p) (:e posp) (:e binary-+) (:type-prescription len)) (theory 'minimal-theory)))) :rule-classes nil)
