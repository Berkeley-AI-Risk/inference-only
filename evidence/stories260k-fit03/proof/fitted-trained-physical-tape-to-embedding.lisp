; Trace a nine-bit word in the fitted tape RAM to every trained embedding coordinate on the same 520 clocks.
(in-package "SV")
(include-book "fitted-trained-embedding-all-coordinates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-ti-mem () (ts-add-reg '("tape_ram" . "ram_MEM") nil))
(defun ts-ti-frame () (svex-call 'concat (list 18432 (ts-ti-mem) (4vec-x))))
(defun ts-ti-response (next) (ts-launch-word 9 '("tape_ram" . "bp_reg_sync") next))
(defun ts-ti-guard (age value width) (m5d-vg-all (list (ts-factor-cursor 0 age) (ts-head-clock-sized width value))))

(defun ts-ti-word-form ()
 (svex-call 'partsel (list (s14-public-limit-term 15 (svex-call '* (list (ts-launch-observe :position) 9))) 9 (ts-ti-frame))))
(defun ts-ti-fast-port (age actual)
 (ts-qd-selected (ts-ti-guard age (ts-launch-observe :position) 7)
   (if actual (ts-ti-response t) (if (equal age 0) (ts-ti-word-form) (ts-ti-response nil)))))
(ts-factor-compare (ts-ti-fast-port 0 t) (ts-ti-fast-port 0 nil) ts-ti-read-lane-assembled)
(ts-factor-compare (ts-ti-fast-port 1 t) (ts-ti-fast-port 1 nil) ts-ti-read-word-holds)

(defun ts-ti-simple (next) (ts-launch-word 10 '("core" . "simple_value") next))
(defun ts-ti-source (age) (if (equal age 2) (ts-ti-response nil) (ts-ti-simple nil)))
(defun ts-ti-result (age actual)
 (if actual (if (equal age 7) (ts-ew-token t) (ts-ti-simple t)) (ts-ti-source age)))
(defun ts-ti-data-port (age actual)
 (ts-qd-selected (ts-ti-guard age (ts-ti-source age) (if (equal age 2) 9 10)) (ts-ti-result age actual)))
(ts-factor-compare (ts-ti-data-port 2 t) (ts-ti-data-port 2 nil) ts-ti-ingest-data-at-2)
(ts-factor-compare (ts-ti-data-port 3 t) (ts-ti-data-port 3 nil) ts-ti-ingest-data-at-3)
(ts-factor-compare (ts-ti-data-port 4 t) (ts-ti-data-port 4 nil) ts-ti-ingest-data-at-4)
(ts-factor-compare (ts-ti-data-port 5 t) (ts-ti-data-port 5 nil) ts-ti-ingest-data-at-5)
(ts-factor-compare (ts-ti-data-port 6 t) (ts-ti-data-port 6 nil) ts-ti-ingest-data-at-6)
(ts-factor-compare (ts-ti-data-port 7 t) (ts-ti-data-port 7 nil) ts-ti-ingest-data-at-7)

(local (defthmd ts-ti-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-ti-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-ti-nat-integer (implies (natp x) (integerp x))))
(local (defthmd ts-ti-live-guard
 (implies (and (ts-factor-clock-p 0 age env) (natp age) (natp width) (unsigned-byte-p width (svex-eval form env)))
  (equal (svex-eval (m5d-vg-all (list (ts-factor-cursor 0 age) (ts-head-clock-sized width form))) env) 1))
 :hints (("Goal" :use ((:instance ts-ti-nat-integer (x age))) :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-ti-known-equality ts-ti-eval-bitand
     ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons (:e car) (:e cdr)
     (:e consp) (:e endp) (:e natp) (:e integerp) (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-old-register
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-ti-word (pos prior)
 (let ((ram (svex-env-lookup (s14-public-register-key '("tape_ram" . "ram_MEM")) prior)))
  (4vec-part-select (* pos 9) 9 (4vec-concat 18432 ram (4vec-x)))))
(local (defthmd ts-ti-eval-multiply
 (implies (integerp (svex-eval form env))
  (equal (svex-eval (svex-call '* (list form 9)) env) (* (svex-eval form env) 9)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-times 4vec-p-when-integerp)))))
(local (defthmd ts-ti-eval-part
 (equal (svex-eval (svex-call 'partsel (list index 9 frame)) env)
  (4vec-part-select (svex-eval index env) 9 (svex-eval frame env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-part-select))))))
(local (defthmd ts-ti-eval-frame
 (equal (svex-eval (svex-call 'concat (list 18432 word (4vec-x))) env) (4vec-concat 18432 (svex-eval word env) (4vec-x)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-concat))))))
(local (defthmd ts-ti-small-address
 (implies (unsigned-byte-p 7 pos) (equal (loghead 15 (* pos 9)) (* pos 9)))
 :hints (("Goal" :in-theory (enable acl2::loghead-identity unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ti-address-is-an-integer (implies (unsigned-byte-p 7 x) (integerp (* x 9)))))
(local (defthmd ts-ti-original-word
 (let* ((env (ts-qn-env p prior)) (pos (svex-eval (ts-launch-observe :position) env)))
  (implies (unsigned-byte-p 7 pos) (equal (svex-eval (ts-ti-word-form) env) (ts-ti-word pos prior))))
 :hints (("Goal" :use ((:instance ts-ti-address-is-an-integer (x (svex-eval (ts-launch-observe :position) (ts-qn-env p prior)))) (:instance ts-ti-old-register (path '("tape_ram" . "ram_MEM")))
       (:instance ts-ti-small-address (pos (svex-eval (ts-launch-observe :position) (ts-qn-env p prior)))))
  :in-theory (union-theories '(ts-ti-word-form ts-ti-frame ts-ti-mem ts-ti-word ts-ti-eval-multiply ts-ti-eval-part ts-ti-eval-frame ts-rng-width-on-an-integer
       unsigned-byte-p integer-range-p ts-ti-address-is-an-integer (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-read-or-hold
 (let ((before (ts-qn-env p prior)) (pos (svex-eval (ts-launch-observe :position) (ts-qn-env p prior))))
 (implies (and (member-equal age '(0 1)) (ts-factor-clock-p 0 age before) (unsigned-byte-p 7 pos))
  (equal (svex-eval (ts-ti-response t) before)
     (if (equal age 0) (ts-ti-word pos prior) (svex-eval (ts-ti-response nil) before)))))
 :hints (("Goal" :use (ts-ti-original-word
      (:instance ts-ti-read-lane-assembled (env (ts-qn-env p prior))) (:instance ts-ti-read-word-holds (env (ts-qn-env p prior)))
      (:instance ts-ti-live-guard (width 7) (form (ts-launch-observe :position)) (env (ts-qn-env p prior)))
      (:instance ts-probability-true-guard-selects-the-expression (env (ts-qn-env p prior)) (en (ts-ti-guard age (ts-launch-observe :position) 7)) (rhs (ts-ti-response t)))
      (:instance ts-probability-true-guard-selects-the-expression (env (ts-qn-env p prior)) (en (ts-ti-guard age (ts-launch-observe :position) 7))
           (rhs (if (equal age 0) (ts-ti-word-form) (ts-ti-response nil)))))
    :in-theory (union-theories '(ts-ti-fast-port ts-ti-guard ts-qd-selected member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp)
       (:e endp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-ti-register-follows-its-write
  (implies (and (member-equal name '(("tape_ram" . "bp_reg_sync") ("core" . "token_q") ("core" . "simple_value")))
                (member-equal width '(9 10)) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                        svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                        (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-follow
 (implies (and (ts-qn-bits-p p) (member-equal width '(9 10))
    (member-equal path '(("tape_ram" . "bp_reg_sync") ("core" . "simple_value") ("core" . "token_q"))))
  (equal (svex-eval (ts-launch-word width path nil) (ts-factor-rising-env p q prior))
         (svex-eval (ts-launch-word width path t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-ti-register-follows-its-write (name path) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-read-edge
 (let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (ts-qn-bits-p p) (member-equal age '(0 1)) (ts-factor-clock-p 0 age env) (unsigned-byte-p 7 pos)
        (equal (svex-eval (ts-launch-observe :position) env) pos))
     (equal (svex-eval (ts-ti-response nil) next) (if (equal age 0) (ts-ti-word pos prior) (svex-eval (ts-ti-response nil) env)))))
 :hints (("Goal" :use (ts-ti-read-or-hold (:instance ts-ti-follow (path '("tape_ram" . "bp_reg_sync")) (width 9)))
  :in-theory (union-theories '(ts-ti-response (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-port-equations
 (implies (member-equal age '(2 3 4 5 6 7))
  (equal (svex-eval (ts-ti-data-port age t) env) (svex-eval (ts-ti-data-port age nil) env)))
 :hints (("Goal" :use (ts-ti-ingest-data-at-2 ts-ti-ingest-data-at-3 ts-ti-ingest-data-at-4 ts-ti-ingest-data-at-5 ts-ti-ingest-data-at-6 ts-ti-ingest-data-at-7)
  :in-theory (union-theories '(member-equal car-cons cdr-cons (:e cdr) (:e car) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-propagate
 (let ((width (if (equal age 2) 9 10)) (value (ts-ti-source age)))
 (implies (and (member-equal age '(2 3 4 5 6 7)) (natp age) (ts-factor-clock-p 0 age env) (unsigned-byte-p width (svex-eval value env)))
  (equal (svex-eval (ts-ti-result age t) env) (svex-eval value env))))
 :hints (("Goal" :use (ts-ti-port-equations (:instance ts-ti-live-guard (width (if (equal age 2) 9 10)) (form (ts-ti-source age)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-ti-guard age (ts-ti-source age) (if (equal age 2) 9 10))) (rhs (ts-ti-result age t)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-ti-guard age (ts-ti-source age) (if (equal age 2) 9 10))) (rhs (ts-ti-source age))))
  :in-theory (union-theories '(ts-ti-result ts-ti-guard ts-ti-data-port ts-qd-selected (:e equal) (:e natp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-data-edge
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)) (width (if (equal age 2) 9 10)) (word (svex-eval (ts-ti-source age) env)))
  (implies (and (member-equal age '(2 3 4 5 6 7)) (natp age) (ts-qn-bits-p p) (ts-factor-clock-p 0 age env) (unsigned-byte-p width word))
   (equal (svex-eval (if (equal age 7) (ts-ew-token nil) (ts-ti-simple nil)) next) word)))
 :hints (("Goal" :use ((:instance ts-ti-propagate (env (ts-qn-env p prior)))
   (:instance ts-ti-follow (path '("core" . "token_q")) (width 10)) (:instance ts-ti-follow (path '("core" . "simple_value")) (width 10)))
  :in-theory (union-theories '(ts-ti-result ts-ew-token ts-ti-simple (:e member-equal) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-ti-first-prior (equal (ts-mp-state-at 0 pins prior) prior) :hints (("Goal" :in-theory (enable ts-mp-state-at)))))
(local (defthmd ts-ti-next-state
 (implies (natp i) (equal (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins)) (ts-mp-state-at (1+ i) pins prior)))
 :hints (("Goal" :expand (ts-mp-state-at (1+ i) pins prior)
     :in-theory (e/d (natp zp) (ts-mp-state-at ts-row-state-after))))))
(local (defthmd ts-ti-before
 (equal (ts-qn-env (nth i pins) (ts-mp-state-at i pins prior)) (ts-mp-env-at i pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at) (theory 'minimal-theory))))))
(local (defthmd ts-ti-after
 (implies (natp i) (equal (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior)) (ts-mp-env-at (1+ i) pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-rising-env ts-ti-next-state ts-mp-env-at) (theory 'minimal-theory))))))

(local (defthmd ts-ti-fields(let ((s (ts-body-state env))) (and (equal (nth 8 s) (svex-eval (ts-launch-observe :position) env)) (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))


(defun ts-ti-entry-p (pos limit pins prior)
 (and (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
      (ts-tailroot-state-p (ts-ed-coordinate 0 pos limit) (nth 0 pins) prior) (ts-nc-live-window-p 8 pins prior)))
(local (defthmd ts-ti-fields-at-tape
 (implies (and (equal (ts-body-state env) (list 1 0 0 i 0 0 0 0 pos limit)) (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-factor-clock-p 0 i env) (equal (svex-eval (ts-launch-observe :position) env) pos)))
 :hints (("Goal" :use (ts-ti-fields) :in-theory (union-theories '(ts-factor-clock-p nth car-cons cdr-cons (:e binary-+) (:e zp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-index-bounds (implies (and (natp i) (< i 8)) (and (<= i 8) (<= i 520)))))
(local (defthmd ts-ti-clock
 (implies (and (ts-ti-entry-p pos limit pins prior) (natp i) (< i 8))
  (and (ts-factor-clock-p 0 i (ts-mp-env-at i pins prior)) (ts-qn-bits-p (nth i pins))
    (equal (svex-eval (ts-launch-observe :position) (ts-mp-env-at i pins prior)) pos)))
 :hints (("Goal" :use (ts-ti-index-bounds (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 8))
   (:instance ts-ed-one-entry-determines-the-tape-and-embedding-controller-through-all-520-clocks (n i))
   (:instance ts-ti-fields-at-tape (env (ts-mp-env-at i pins prior))))
 :in-theory (union-theories '(ts-ti-entry-p ts-tailroot-state-p ts-ed-coordinate ts-mp-env-at (:e <) (:e natp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-two-clocks
 (implies (ts-ti-entry-p pos limit pins prior)
   (equal (svex-eval (ts-ti-response nil) (ts-mp-env-at 2 pins prior)) (ts-ti-word pos prior)))
 :hints (("Goal" :use ((:instance ts-ti-clock (i 0)) (:instance ts-ti-clock (i 1)) (:instance ts-ti-after (i 0)) (:instance ts-ti-after (i 1))
    (:instance ts-ti-read-edge (age 0) (p (nth 0 pins)) (q (nth 1 pins)) (prior (ts-mp-state-at 0 pins prior)))
    (:instance ts-ti-read-edge (age 1) (p (nth 1 pins)) (q (nth 2 pins)) (prior (ts-mp-state-at 1 pins prior)))
    ts-ti-first-prior)
    :in-theory (union-theories '(ts-ti-before ts-ti-entry-p (:e binary-+) (:e member-equal) (:e natp) (:e <) (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ti-width-of-legal-id (implies (unsigned-byte-p 9 token) (unsigned-byte-p 10 token))))
(local (defthmd ts-ti-stage-data
 (let* ((env (ts-mp-env-at i pins prior)) (next (ts-mp-env-at (1+ i) pins prior)) (word (svex-eval (ts-ti-source i) env)))
  (implies (and (ts-ti-entry-p pos limit pins prior) (member-equal i '(2 3 4 5 6 7)) (unsigned-byte-p (if (equal i 2) 9 10) word))
    (equal (svex-eval (if (equal i 7) (ts-ew-token nil) (ts-ti-simple nil)) next) word)))
 :hints (("Goal" :use (ts-ti-clock ts-ti-after (:instance ts-ti-data-edge (age i) (p (nth i pins)) (q (nth (1+ i) pins))
            (prior (ts-mp-state-at i pins prior))))
  :in-theory (union-theories '(ts-ti-before member-equal car-cons cdr-cons (:e member-equal) (:e car) (:e cdr) (:e consp)
       (:e binary-+) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ti-the-token-ingest-instruction-captures-the-original-physical-tape-cell
 (implies (and (ts-ti-entry-p pos limit pins prior) (unsigned-byte-p 9 (ts-ti-word pos prior)))
    (equal (ts-ed-token-at 8 pins prior) (ts-ti-word pos prior)))
 :hints (("Goal" :use (ts-ti-two-clocks (:instance ts-ti-width-of-legal-id (token (ts-ti-word pos prior)))
   (:instance ts-ti-stage-data (i 2)) (:instance ts-ti-stage-data (i 3)) (:instance ts-ti-stage-data (i 4)) (:instance ts-ti-stage-data (i 5)) (:instance ts-ti-stage-data (i 6)) (:instance ts-ti-stage-data (i 7)))
  :in-theory (union-theories '(ts-ti-source ts-ed-token-at (:e binary-+) (:e equal) (:e member-equal) (:e natp))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-ti-the-520-clocks-from-a-live-tape-cell-through-embedding-deliver-its-complete-trained-vector
 (let* ((token (ts-ti-word pos prior)) (after (ts-mp-state-at 520 pins prior))
        (expected (acl2::tp-read (list :rom :emb 0 token probe) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-ed-entry-p pos limit pins prior) (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe))
    (and (equal (ts-ed-token-at 520 pins prior) token) (equal (ts-x-word probe after) (loghead 16 expected))
         (ts-tailroot-state-p (list 1 0 2 0 0 0 0 0 pos limit) (nth 520 pins) after))))
 :hints (("Goal" :use (ts-ed-the-complete-embedding-vector-reaches-first-layer-normalization-on-one-history
    ts-ti-the-token-ingest-instruction-captures-the-original-physical-tape-cell
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 520) (i 8)))
    :in-theory (union-theories '(ts-ti-entry-p ts-ed-entry-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
