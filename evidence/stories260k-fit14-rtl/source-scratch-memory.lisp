(in-package "SV")
(include-book "source-register-carry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The delay table holds each packed array. Its last declared word is in
; the low bits. Q, RE, RA, WE, WA and RESULT are named source contacts.

(defconst *s260-local-arrays*
  '(("x" 16 64 6) ("n" 16 64 6) ("q" 40 64 6) ("k" 40 32 5)
    ("v" 40 32 5) ("out" 40 64 6) ("score" 40 1024 10) ("prob" 32 1024 10)
    ("max" 48 8 3) ("sum" 40 8 3) ("att" 56 64 6) ("gate" 40 172 8)
    ("up" 40 172 8) ("logit" 40 512 9)))

(defun s260-core-delayed (name)
  (make-svar :name (cons "core" name) :delay 1))
(defund s260-array-high-pins ()
  (list (cons "clk" 1) (cons (make-svar :name "clk" :delay 1) 0)))

(defun s260-delayed-vars (names)
  (if (endp names) nil (cons (s260-core-delayed (car names)) (s260-delayed-vars (cdr names)))))
(defun s260-array-fields (name)
  (list (str::cat name "_mem") (str::cat name "_q") (str::cat name "_re")
        (str::cat name "_ra") (str::cat name "_we") (str::cat name "_wa") "result"))

(defun s260-key-rhses (keys eqs)
  (if (endp keys) nil (cons (svex-lookup (car keys) eqs) (s260-key-rhses (cdr keys) eqs))))

(defun s260-array-address (a addr) (4vec-concat (nfix a) addr 0))
(defun s260-array-offset (w depth a addr)
  (4vec-times (nfix w) (4vec-minus (1- (nfix depth)) (s260-array-address a addr))))
(defund s260-array-transition (w depth a m q re ra we wa d)
  (let* ((bits (* (nfix w) (nfix depth)))
         (ro (s260-array-offset w depth a ra))
         (wo (s260-array-offset w depth a wa)))
    (list (4vec-concat bits (4vec-?* (4vec-concat 1 we 0) (4vec-part-install wo (nfix w) m d) m) 0)
          (4vec-concat (nfix w) (4vec-?* (4vec-concat 1 re 0)
                             (4vec-part-select ro (nfix w) (4vec-concat bits m (4vec-x))) q) 0))))
(defthmd s260-integer-expression-denotes
  (implies (integerp x) (equal (svex-eval x env) x))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix))))

(defmacro s260-memory-op (op &rest args)
  `(svex-call ',op (list ,@args)))
(defun s260-ram-address-expr (width depth abits address)
  (s260-memory-op * (svex-quote (nfix width))
    (s260-memory-op b- (svex-quote (1- (nfix depth)))
      (s260-memory-op concat (svex-quote (nfix abits)) address 0))))
(defun s260-array-template (width depth abits vars)
  (b* (((list mem q re ra we wa data) vars)
       (w (svex-quote (nfix width)))
       (bits (svex-quote (* (nfix width) (nfix depth))))
       (read-off (s260-ram-address-expr width depth abits ra))
       (write-off (s260-ram-address-expr width depth abits wa)))
    (list (s260-memory-op concat bits
            (s260-memory-op ?* (s260-memory-op concat 1 we 0)
              (s260-memory-op partinst write-off w mem data) mem) 0)
          (s260-memory-op concat w
            (s260-memory-op ?* (s260-memory-op concat 1 re 0)
              (s260-memory-op partsel read-off w (s260-memory-op concat bits mem (svex-quote (4vec-x)))) q) 0))))
(defthmd s260-literal-ram-value
  (equal (svex-eval (svex-quote x) env) (4vec-fix x))
  :hints (("Goal" :in-theory (enable svex-eval))))
(defthmd s260-evaluate-array-concat
  (equal (svex-eval (s260-memory-op concat a b c) env)
         (4vec-concat (svex-eval a env) (svex-eval b env) (svex-eval c env)))
  :hints (("Goal" :in-theory (e/d (svex-apply) (svex-call svex-eval 4vec-concat)))))
(defthmd s260-evaluate-array-?*
  (equal (svex-eval (s260-memory-op ?* a b c) env)
         (4vec-?* (svex-eval a env) (svex-eval b env) (svex-eval c env)))
  :hints (("Goal" :in-theory (e/d (svex-apply) (svex-call svex-eval 4vec-?*)))))
(defthmd s260-evaluate-array-part-install
  (equal (svex-eval (s260-memory-op partinst a b c d) env)
         (4vec-part-install (svex-eval a env) (svex-eval b env) (svex-eval c env) (svex-eval d env)))
  :hints (("Goal" :in-theory (e/d (svex-apply) (svex-call svex-eval 4vec-part-install)))))
(defthmd s260-evaluate-array-part-select
  (equal (svex-eval (s260-memory-op partsel a b c) env)
         (4vec-part-select (svex-eval a env) (svex-eval b env) (svex-eval c env)))
  :hints (("Goal" :in-theory (e/d (svex-apply) (svex-call svex-eval 4vec-part-select)))))
(defthmd s260-evaluate-array-times
  (equal (svex-eval (s260-memory-op * a b) env)
         (4vec-times (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (e/d (svex-apply) (svex-call svex-eval 4vec-times)))))
(defthmd s260-evaluate-array-minus
  (equal (svex-eval (s260-memory-op b- a b) env)
         (4vec-minus (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (e/d (svex-apply) (svex-call svex-eval 4vec-minus)))))
(defthmd s260-array-x-evaluates
  (equal (svex-eval (quote (-1 . 0)) env) (4vec-x))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val))))
(defthmd s260-array-template-denotes
  (b* (((list m q re ra we wa d) vars))
    (equal (svexlist-eval (s260-array-template w depth abits vars) env)
           (s260-array-transition w depth abits (svex-eval m env) (svex-eval q env)
             (svex-eval re env) (svex-eval ra env) (svex-eval we env) (svex-eval wa env) (svex-eval d env))))
  :hints (("Goal" :in-theory (union-theories '(s260-array-template s260-ram-address-expr s260-array-transition s260-array-address s260-array-offset
                  s260-evaluate-array-concat s260-evaluate-array-?* s260-evaluate-array-part-install s260-evaluate-array-part-select s260-evaluate-array-times s260-evaluate-array-minus
                  s260-literal-ram-value s260-array-x-evaluates svexlist-eval-of-cons svexlist-eval-nil (:e svex-eval) s260-integer-expression-denotes (:e integerp) (:e 4vec-p) (:t nfix) (:e svex-quote) (:e 4vec-fix)  4vec-fix-of-4vec car-cons cdr-cons nth (:e zp) (:e binary-+) 4vec-p-when-integerp) (theory 'minimal-theory)))))

(defun s260-key-list-known (keys eqs)
  (if (endp keys) t (and (svex-lookup (car keys) eqs) (s260-key-list-known (cdr keys) eqs))))
(defun s260-key-values (keys snapshot)
  (if (endp keys) nil (cons (svex-env-lookup (car keys) snapshot) (s260-key-values (cdr keys) snapshot))))
(defthmd s260-key-rhses-denote
  (implies (s260-key-list-known keys eqs)
           (equal (svexlist-eval (s260-key-rhses keys eqs) env) (s260-key-values keys (svex-alist-eval eqs env))))
  :hints (("Goal" :induct (len keys) :in-theory (enable s260-key-list-known s260-key-values svexlist-eval))))
(defthmd s260-formal-keys-denote
  (equal (svexlist-eval (s260-formal-port-vars keys) env) (s260-key-values keys env))
  :hints (("Goal" :induct (len keys) :in-theory (enable s260-key-values s260-formal-port-vars svexlist-eval svex-eval))))
(defun s260-state-keyp (key)
  (and (svar-p key) (not (member-equal key '("clk" "rst_n" "uart_rx")))
       (not (member-equal key (svarlist-fix (s260-path-keys *s260-fixed-input-paths*))))))
(defun s260-state-key-listp (keys)
  (if (endp keys) t (and (s260-state-keyp (car keys)) (s260-state-key-listp (cdr keys)))))
(defthmd s260-lookup-key-in-driving-state
  (implies (s260-state-keyp key)
           (equal (svex-env-lookup key (s260-driving-env prior clk rst rx fixed)) (svex-env-lookup key prior)))
  :hints (("Goal" :in-theory (e/d (s260-state-keyp s260-driving-env s260-lookup-beyond-pins
                         svex-env-lookup svex-env-boundp s260-absent-extracted-key) (s260-path-keys)))))
(defthmd s260-lookup-keys-in-driving-state
  (implies (s260-state-key-listp keys)
           (equal (s260-key-values keys (s260-driving-env prior clk rst rx fixed)) (s260-key-values keys prior)))
  :hints (("Goal" :induct (len keys) :in-theory (e/d (s260-key-values s260-lookup-key-in-driving-state)
                                       (s260-driving-env s260-state-keyp s260-path-keys)))))
(defthmd s260-captured-clock-equation
  (s260-checked-port-p *s260-clock-past* (car (s260-machine)) '(("clk" . 0)) 0)
  :hints (("Goal" :in-theory (union-theories '((:e s260-checked-port-p) (:e s260-machine) (:e car)) (theory 'minimal-theory)))))
(defthmd s260-low-samples-clock-for-every-reset-value
  (equal (svex-env-lookup *s260-clock-past* (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 rst rx fixed))) 0)
  :hints (("Goal" :use (s260-captured-clock-equation s260-driving-low-clock
             (:instance s260-checked-port-denotes (key *s260-clock-past*) (expected 0) (equations (car (s260-machine)))
                        (bindings '(("clk" . 0))) (env (s260-driving-env prior 0 rst rx fixed)))) :in-theory (theory 'minimal-theory))))
(defthmd s260-array-high-agrees
  (implies (equal (svex-env-lookup *s260-clock-past* prior) 0)
           (s260-binding-agrees-p (s260-array-high-pins) (s260-driving-env prior 1 rst rx fixed)))
  :hints (("Goal" :use ((:instance s260-lookup-key-in-driving-state (key *s260-clock-past*) (clk 1)))
           :in-theory (enable s260-array-high-pins s260-binding-agrees-p s260-driving-env svex-env-lookup s260-state-keyp))))
(defun s260-evaluate-array-inputs (width depth abits args)
  (b* (((list mem q re ra we wa d) args)) (s260-array-transition width depth abits mem q re ra we wa d)))
(defthmd s260-seven-array-inputs-denote
  (implies (equal (len vars) 7)
           (equal (svexlist-eval (s260-array-template width depth abits vars) env)
                  (s260-evaluate-array-inputs width depth abits (svexlist-eval vars env))))
  :hints (("Goal" :use ((:instance s260-array-template-denotes (w width)))
           :expand ((len vars) (len (cdr vars)) (len (cddr vars)) (len (cdddr vars))
                    (len (cddddr vars)) (len (cdr (cddddr vars))) (len (cddr (cddddr vars)))
                    (svexlist-eval vars env) (svexlist-eval (cdr vars) env) (svexlist-eval (cddr vars) env)
                    (svexlist-eval (cdddr vars) env) (svexlist-eval (cddddr vars) env)
                    (svexlist-eval (cdr (cddddr vars)) env) (svexlist-eval (cddr (cddddr vars)) env))
           :in-theory (e/d (s260-evaluate-array-inputs) (s260-array-template s260-array-transition svexlist-eval svex-eval)))))

(defund s260-array-low-observations-okp (mem keys ports width depth next table)
  (let* ((pins '(("clk" . 0))) (bits (* (nfix width) (nfix depth)))
         (crop (svex-call 'concat (list (svex-quote bits) (svex-var mem) 0))))
    (and (s260-state-keyp mem) (svex-lookup mem next) (s260-key-list-known keys next)
         (s260-projected-paths-known-p ports table)
         (hons-equal (s260-specialize-expressions (list (svex-lookup mem next)) pins) (list crop))
         (s260-release-agrees (s260-specialize-expressions (s260-key-rhses keys next) pins)
                              (s260-specialize-expressions (s260-port-rhses ports table) pins)))))
(defthmd s260-memory-variable-evaluates
  (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
  :hints (("Goal" :in-theory (enable svex-eval))))
(defthm s260-matching-specialization-denotes
  (implies (and (equal (s260-specialize-expressions xs pins) target) (s260-binding-agrees-p pins env))
           (equal (svexlist-eval xs env) (svexlist-eval target env)))
  :hints (("Goal" :use ((:instance s260-specialized-expressions-denote (bindings pins)))
           :in-theory (theory 'minimal-theory))) :rule-classes nil)
(defthmd s260-array-low-observations-denote
  (implies (s260-array-low-observations-okp mem keys ports width depth next table)
    (let* ((lo (s260-driving-env prior 0 rst rx fixed)) (saved (svex-alist-eval next lo)) (pre (svex-alist-eval table lo)))
      (and (equal (svex-env-lookup mem saved) (4vec-concat (* (nfix width) (nfix depth)) (svex-env-lookup mem prior) 0))
           (equal (s260-key-values keys saved) (s260-port-values ports pre)))))
  :hints (("Goal" :use (s260-driving-low-clock
                (:instance s260-matching-specialization-denotes (target (list (svex-call (quote concat) (list (svex-quote (* (nfix width) (nfix depth))) (svex-var mem) 0)))) (xs (list (svex-lookup mem next)))
                           (pins '(("clk" . 0))) (env (s260-driving-env prior 0 rst rx fixed)))
                (:instance s260-identical-register-words-denote
                        (env (s260-driving-env prior 0 rst rx fixed))
                        (xs (s260-specialize-expressions (s260-key-rhses keys next) '(("clk" . 0))))
                        (ys (s260-specialize-expressions (s260-port-rhses ports table) '(("clk" . 0))))))
           :in-theory (union-theories '(s260-array-low-observations-okp hons-equal
                 s260-specialized-expressions-denote s260-key-rhses-denote s260-projected-expressions-denote
                 svexlist-eval-of-cons svexlist-eval-nil s260-evaluate-array-concat s260-literal-ram-value
                 s260-integer-expression-denotes (:e integerp) (:e svex-eval) (:t nfix) 4vec-fix-of-4vec 4vec-p-when-integerp
                 s260-memory-variable-evaluates s260-lookup-key-in-driving-state svex-env-lookup-of-svex-alist-eval
                 s260-equal-conses car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-array-high-update-okp (mem q keys width depth abits next table)
  (let* ((vars (s260-formal-port-vars keys))
         (actual (list (svex-lookup mem next) (svex-lookup q table))))
    (and (svex-lookup mem next) (svex-lookup q table) (equal (len vars) 7)
         (s260-state-key-listp keys)
         (hons-equal (s260-specialize-expressions actual (s260-array-high-pins))
                     (s260-array-template width depth abits vars)))))
(defthmd s260-array-high-update-denotes
  (implies (and (s260-array-high-update-okp mem q keys width depth abits next table)
                (equal (svex-env-lookup *s260-clock-past* saved) 0))
    (let ((hi (s260-driving-env saved 1 rst rx fixed)))
      (equal (list (svex-env-lookup mem (svex-alist-eval next hi)) (svex-env-lookup q (svex-alist-eval table hi)))
             (s260-evaluate-array-inputs width depth abits (s260-key-values keys saved)))))
  :hints (("Goal" :use ((:instance s260-array-high-agrees (prior saved))
               (:instance s260-matching-specialization-denotes (target (s260-array-template width depth abits (s260-formal-port-vars keys))) (xs (list (svex-lookup mem next) (svex-lookup q table)))
                          (pins (s260-array-high-pins)) (env (s260-driving-env saved 1 rst rx fixed))))
           :in-theory (union-theories '(s260-array-high-update-okp hons-equal s260-seven-array-inputs-denote
                       s260-formal-keys-denote s260-lookup-keys-in-driving-state svexlist-eval-of-cons svexlist-eval-nil
                       svex-env-lookup-of-svex-alist-eval) (theory 'minimal-theory)))))

(defund s260-array-bank-okay (row next table)
  (b* (((list name w depth abits) row)
       (fields (s260-array-fields name)) (keys (s260-delayed-vars fields))
       (mem (car keys)) (q (make-svar :name (cons "core" (cadr fields))))
       (ports (s260-child-paths '("core") (cdr fields))))
    (and (s260-array-low-observations-okp mem (cdr keys) ports w depth next table)
         (s260-array-high-update-okp mem q keys w depth abits next table))))
(defun s260-check-array-banks (rows next table)
  (if (endp rows) t (and (s260-array-bank-okay (car rows) next table) (s260-check-array-banks (cdr rows) next table))))
(defthmd s260-all-source-array-banks-checked
  (s260-check-array-banks *s260-local-arrays* (car (s260-machine)) (cadr (s260-machine)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-check-array-banks) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-checked-array-bank-member
  (implies (and (member-equal row rows) (s260-check-array-banks rows next table)) (s260-array-bank-okay row next table))
  :hints (("Goal" :induct (len rows) :in-theory (union-theories '(member-equal s260-check-array-banks endp (:induction len)) (theory 'minimal-theory)))))
(defthmd s260-whole-clock-array-update
  (implies (and (s260-array-low-observations-okp mem keys ports width depth (car (s260-machine)) (cadr (s260-machine)))
                (s260-array-high-update-okp mem q (cons mem keys) width depth abits (car (s260-machine)) (cadr (s260-machine))))
    (let ((edge (s260-service-rise prior pins fixed)))
      (equal (list (svex-env-lookup mem (mv-nth 0 edge)) (svex-env-lookup q (mv-nth 2 edge)))
             (s260-evaluate-array-inputs width depth abits
                (cons (4vec-concat (* (nfix width) (nfix depth)) (svex-env-lookup mem prior) 0)
                      (s260-port-values ports (mv-nth 1 edge)))))))
  :hints (("Goal" :use ((:instance s260-low-samples-clock-for-every-reset-value (rst (car pins)) (rx (cadr pins)))
                   (:instance s260-array-low-observations-denote (rst (car pins)) (rx (cadr pins)) (next (car (s260-machine))) (table (cadr (s260-machine))))
                   (:instance s260-array-high-update-denotes (keys (cons mem keys)) (rst (car pins)) (rx (cadr pins))
                              (next (car (s260-machine))) (table (cadr (s260-machine)))
                              (saved (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))))
           :expand ((:free (e) (s260-key-values (cons mem keys) e)))
           :in-theory (union-theories '(s260-service-rise s260-half-from-driving-env mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-array-memory-key (name) (s260-core-delayed (str::cat name "_mem")))
(defund s260-array-q-key (name) (make-svar :name (cons "core" (str::cat name "_q"))))
(defund s260-array-port-paths (name) (s260-child-paths '("core") (cdr (s260-array-fields name))))
(defthm stories260k-rtl-all-fourteen-scratch-memories-follow-their-observed-read-and-write-ports
  (implies (member-equal row *s260-local-arrays*)
    (b* (((list name width depth abits) row) (mem (s260-array-memory-key name)) (edge (s260-service-rise prior pins fixed))
         (pre (mv-nth 1 edge)) (next (mv-nth 0 edge)) (post (mv-nth 2 edge))
         (before (4vec-concat (* (nfix width) (nfix depth)) (svex-env-lookup mem prior) 0)))
      (equal (list (svex-env-lookup mem next) (svex-env-lookup (s260-array-q-key name) post))
             (s260-evaluate-array-inputs width depth abits (cons before (s260-port-values (s260-array-port-paths name) pre))))))
  :hints (("Goal" :use (s260-all-source-array-banks-checked
                      (:instance s260-checked-array-bank-member (rows *s260-local-arrays*)
                                 (next (car (s260-machine))) (table (cadr (s260-machine))))
                      (:instance s260-whole-clock-array-update (mem (s260-array-memory-key (car row))) (q (s260-array-q-key (car row)))
                                 (keys (s260-delayed-vars (cdr (s260-array-fields (car row))))) (ports (s260-array-port-paths (car row)))
                                 (width (cadr row)) (depth (caddr row)) (abits (cadddr row))))
           :in-theory (union-theories '(s260-array-bank-okay s260-array-memory-key s260-array-q-key s260-array-port-paths
                                        s260-array-fields s260-delayed-vars car-cons cdr-cons endp (:e consp)) (theory 'minimal-theory))))
  :rule-classes nil)
