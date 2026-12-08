(in-package "SV")

(include-book "source-observer-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Two evaluations of the same delay table have identical keys and order.
; Only the saved external RX pad is allowed to differ across the reset.
(defun s260-delay-rows-agree (except a b)
  (if (atom a) (equal a b)
    (and (consp b) (equal (caar a) (caar b)) (consp (car a)) (consp (car b))
         (or (member-equal (caar a) except) (equal (cdar a) (cdar b)))
         (s260-delay-rows-agree except (cdr a) (cdr b)))))
(defthm s260-identical-delay-rows
 (implies (s260-delay-rows-agree nil a b) (equal a b))
 :hints (("Goal" :induct (s260-delay-rows-agree nil a b))) :rule-classes nil)
(defthmd s260-delay-rows-lookup
 (implies (and (s260-delay-rows-agree except a b) (not (member-equal (svar-fix k) except)))
     (equal (svex-env-lookup k a) (svex-env-lookup k b)))
 :hints (("Goal" :induct (s260-delay-rows-agree except a b) :in-theory (enable svex-env-lookup hons-assoc-equal))))
(defthmd s260-delay-rows-denote-agreement
 (implies (and (svarlist-p except) (s260-delay-rows-agree except a b)) (svex-envs-agree-except except a b))
 :hints (("Goal" :use ((:instance svex-envs-agree-except-by-witness (vars except) (x a) (y b))
          (:instance s260-delay-rows-lookup (k (svex-envs-agree-except-witness except a b))))
          :in-theory (union-theories '(svarlist-fix-when-svarlist-p) (theory 'minimal-theory)))))
; Most equations omit RX syntactically. For the few that mention it,
; specialize the actual equation at the measured clock and reset levels.
(defun s260-rhs-ignores (except rhs bindings)
 (or (not (intersectp-equal except (svex-vars rhs)))
     (not (intersectp-equal except (svexlist-vars (s260-specialize-expressions (list rhs) bindings))))))
(defthmd s260-rhs-ignores-denotes
 (implies (and (svarlist-p except) (s260-rhs-ignores except rhs bindings)
               (s260-binding-agrees-p bindings a) (s260-binding-agrees-p bindings b) (svex-envs-agree-except except a b))
    (equal (svex-eval rhs a) (svex-eval rhs b)))
 :hints (("Goal" :use ((:instance svex-eval-when-agree-except-non-intersecting (vars except) (x rhs) (env1 a) (env2 b))
    (:instance svexlist-eval-when-agree-except-non-intersecting (vars except) (x (s260-specialize-expressions (list rhs) bindings)) (env1 a) (env2 b))
    (:instance s260-specialized-expressions-denote (xs (list rhs)) (env a)) (:instance s260-specialized-expressions-denote (xs (list rhs)) (env b)))
    :in-theory (union-theories '(s260-rhs-ignores svexlist-eval car-cons cdr-cons endp atom (:e consp) (:e svexlist-eval) svarlist-fix-when-svarlist-p cons-equal) (theory 'minimal-theory)))))
(defun s260-delay-support-okp (table skip except bindings)
 (if (atom table) t
   (and (or (member-equal (caar table) skip) (s260-rhs-ignores except (cdar table) bindings))
        (s260-delay-support-okp (cdr table) skip except bindings))))
(defthmd s260-delay-support-denotes
 (implies (and (svex-alist-p table) (svarlist-p except) (s260-delay-support-okp table skip except bindings)
               (s260-binding-agrees-p bindings a) (s260-binding-agrees-p bindings b) (svex-envs-agree-except except a b))
   (s260-delay-rows-agree skip (svex-alist-eval table a) (svex-alist-eval table b)))
 :hints (("Goal" :induct (len table) :in-theory (enable s260-delay-support-okp s260-delay-rows-agree svex-alist-eval svex-alist-p)
          :do-not '(generalize))
         (and stable-under-simplificationp '(:use ((:instance s260-rhs-ignores-denotes (rhs (cdar table))))))))

(defthmd s260-driving-lookup-with-pin-priority
 (equal (svex-env-lookup k (s260-driving-env prior clk rst rx fixed))
    (cond ((equal (svar-fix k) "clk") (4vec-fix clk))
          ((equal (svar-fix k) "rst_n") (4vec-fix rst))
          ((equal (svar-fix k) "uart_rx") (4vec-fix rx))
          ((svex-env-boundp k (svex-env-extract (s260-path-keys *s260-fixed-input-paths*) fixed))
           (svex-env-lookup k (svex-env-extract (s260-path-keys *s260-fixed-input-paths*) fixed)))
          (t (svex-env-lookup k prior))))
 :hints (("Goal" :cases ((equal (svar-fix k) "clk") (equal (svar-fix k) "rst_n") (equal (svar-fix k) "uart_rx"))
  :in-theory (union-theories '(s260-driving-env svex-env-lookup-of-cons svex-env-lookup-of-append car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-driving-agrees-except-lookup
 (implies (and (svarlist-p input-mask) (svarlist-p prior-mask) (subsetp-equal prior-mask input-mask)
       (or (equal rx1 rx2) (member-equal "uart_rx" input-mask)) (svex-envs-agree-except prior-mask a b)
       (not (member-equal (svar-fix k) input-mask)))
    (equal (svex-env-lookup k (s260-driving-env a clk rst rx1 fixed))
           (svex-env-lookup k (s260-driving-env b clk rst rx2 fixed))))
 :hints (("Goal" :use ((:instance svex-envs-agree-except-implies (vars prior-mask) (x a) (y b) (var k)))
     :in-theory (union-theories '(s260-driving-lookup-with-pin-priority acl2::subsetp-member svarlist-fix-when-svarlist-p) (theory 'minimal-theory)))))
(defthmd s260-driving-agrees-except
 (implies (and (svarlist-p input-mask) (svarlist-p prior-mask) (subsetp-equal prior-mask input-mask)
       (or (equal rx1 rx2) (member-equal "uart_rx" input-mask)) (svex-envs-agree-except prior-mask a b))
    (svex-envs-agree-except input-mask (s260-driving-env a clk rst rx1 fixed) (s260-driving-env b clk rst rx2 fixed)))
 :hints (("Goal" :use ((:instance svex-envs-agree-except-by-witness (vars input-mask) (x (s260-driving-env a clk rst rx1 fixed)) (y (s260-driving-env b clk rst rx2 fixed)))
        (:instance s260-driving-agrees-except-lookup (k (svex-envs-agree-except-witness input-mask (s260-driving-env a clk rst rx1 fixed) (s260-driving-env b clk rst rx2 fixed)))))
        :in-theory (union-theories '(svarlist-fix-when-svarlist-p) (theory 'minimal-theory)))))
(defconst *s260-rx-pin* '("uart_rx"))
(defconst *s260-rx-delay* '((:var "uart_rx" . 1)))
(defconst *s260-rx-pin-and-delay* '("uart_rx" (:var "uart_rx" . 1)))
(defconst *s260-reset-rise-inputs* '(("clk" . 1) ("rst_n" . 0) ((:var "clk" . 1) . 0)))
(defconst *s260-following-low-inputs* '(("clk" . 0) ((:var "clk" . 1) . 1) ((:var "rst_n" . 1) . 0)))
(defthmd s260-reset-rx-support-checked
 (let ((next (car (s260-machine))) (ports (s260-instrumented-ports)))
   (and (svex-alist-p next) (svex-alist-p ports)
        (s260-delay-support-okp next *s260-rx-delay* *s260-rx-pin* nil)
        (s260-delay-support-okp next *s260-rx-delay* *s260-rx-pin-and-delay* *s260-reset-rise-inputs*)
        (s260-delay-support-okp next nil *s260-rx-delay* *s260-following-low-inputs*)
        (s260-delay-support-okp ports nil *s260-rx-delay* *s260-following-low-inputs*)
        (equal (svex-lookup '(:var "clk" . 1) next) '(concat 1 "clk" 0))
        (equal (svex-lookup '(:var "rst_n" . 1) next) '(concat 1 "rst_n" 0))
        (not (member-equal '(:var "clk" . 1) (s260-path-keys *s260-fixed-input-paths*)))
        (not (member-equal '(:var "rst_n" . 1) (s260-path-keys *s260-fixed-input-paths*)))))
 :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e s260-instrumented-ports) (:e svex-alist-p) (:e s260-delay-support-okp)
     (:e svex-lookup) (:e equal) (:e member-equal) (:e s260-path-keys)) (theory 'minimal-theory)))))

(defund s260-next-half (prior clk rst rx fixed)
 (svex-alist-eval (car (s260-machine)) (s260-driving-env prior clk rst rx fixed)))
(defthmd s260-extracted-boundp
 (iff (svex-env-boundp k (svex-env-extract keys env)) (member-equal (svar-fix k) (svarlist-fix keys)))
 :hints (("Goal" :induct (len keys) :in-theory (enable svex-env-boundp svex-env-extract svarlist-fix))))
(defthmd s260-saved-clock-and-reset-at-half
 (implies (and (bitp clk) (bitp rst))
  (and (equal (svex-env-lookup '(:var "clk" . 1) (s260-next-half prior clk rst rx fixed)) (4vec-fix clk))
      (equal (svex-env-lookup '(:var "rst_n" . 1) (s260-next-half prior clk rst rx fixed)) (4vec-fix rst))))
 :hints (("Goal" :cases ((equal clk 0) (equal rst 0)) :use (s260-reset-rx-support-checked)
          :in-theory (union-theories '(s260-next-half svex-env-lookup-of-svex-alist-eval bitp svex-env-fastlookup svex-eval svexlist-eval (:e svex-quote->val) (:e svex-call->args) (:e svex-call->fn) (:e svex-apply) (:e 4vec-fix) (:e car) (:e cdr) (:e atom) (:e consp) (:e svexlist-eval) (:e svex-eval) car-cons cdr-cons s260-driving-lookup-with-pin-priority
            (:e svar-fix) (:e svex-kind) (:e svex-var->name) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-clock-markers-in-driving-env
 (and (equal (svex-env-lookup '(:var "clk" . 1) (s260-driving-env prior clk rst rx fixed)) (svex-env-lookup '(:var "clk" . 1) prior))
      (equal (svex-env-lookup '(:var "rst_n" . 1) (s260-driving-env prior clk rst rx fixed)) (svex-env-lookup '(:var "rst_n" . 1) prior)))
 :hints (("Goal" :use (s260-reset-rx-support-checked)
  :in-theory (union-theories '(s260-driving-lookup-with-pin-priority s260-extracted-boundp (:e s260-path-keys) (:e equal) (:e svar-fix) (:e svarlist-fix) (:e member-equal)) (theory 'minimal-theory)))))
(defthmd s260-agreement-at-reset-rise
 (s260-binding-agrees-p *s260-reset-rise-inputs* (s260-driving-env (s260-next-half prior 0 0 rx fixed) 1 0 rx fixed))
 :hints (("Goal" :in-theory (union-theories '(s260-binding-agrees-p s260-clock-markers-in-driving-env s260-saved-clock-and-reset-at-half
      s260-driving-lookup-with-pin-priority (:e 4vec-fix) (:e svar-fix) (:e atom) (:e consp) (:e svar-p) (:e integerp) (:e bitp) (:e equal) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-agreement-on-next-low-phase
 (s260-binding-agrees-p *s260-following-low-inputs* (s260-driving-env (s260-next-half mid 1 0 old-rx fixed) 0 rst rx fixed))
 :hints (("Goal" :in-theory (union-theories '(s260-binding-agrees-p s260-clock-markers-in-driving-env s260-saved-clock-and-reset-at-half
      s260-driving-lookup-with-pin-priority (:e 4vec-fix) (:e svar-fix) (:e atom) (:e consp) (:e svar-p) (:e integerp) (:e bitp) (:e equal) (:e car) (:e cdr)) (theory 'minimal-theory)))))

(defthmd s260-masked-half-denotes
 (implies (and (svex-alist-p table) (svarlist-p skip) (svarlist-p input-mask) (svarlist-p prior-mask) (subsetp-equal prior-mask input-mask)
       (or (equal rx1 rx2) (member-equal "uart_rx" input-mask)) (svex-envs-agree-except prior-mask a b)
       (s260-delay-support-okp table skip input-mask bindings)
       (s260-binding-agrees-p bindings (s260-driving-env a clk rst rx1 fixed))
       (s260-binding-agrees-p bindings (s260-driving-env b clk rst rx2 fixed)))
   (let ((x (svex-alist-eval table (s260-driving-env a clk rst rx1 fixed)))
         (y (svex-alist-eval table (s260-driving-env b clk rst rx2 fixed))))
     (and (svex-envs-agree-except skip x y) (implies (not skip) (equal x y)))))
 :hints (("Goal" :use (s260-driving-agrees-except
    (:instance s260-delay-support-denotes (except input-mask) (a (s260-driving-env a clk rst rx1 fixed)) (b (s260-driving-env b clk rst rx2 fixed)))
    (:instance s260-delay-rows-denote-agreement (except skip) (a (svex-alist-eval table (s260-driving-env a clk rst rx1 fixed)))
       (b (svex-alist-eval table (s260-driving-env b clk rst rx2 fixed))))
    (:instance s260-identical-delay-rows (a (svex-alist-eval table (s260-driving-env a clk rst rx1 fixed)))
       (b (svex-alist-eval table (s260-driving-env b clk rst rx2 fixed)))))
   :in-theory (theory 'minimal-theory))))
(defthmd s260-reset-low-may-retain-just-the-rx-pin
 (svex-envs-agree-except *s260-rx-delay* (s260-next-half prior 0 0 rx1 fixed) (s260-next-half prior 0 0 rx2 fixed))
 :hints (("Goal" :use (s260-reset-rx-support-checked
      (:instance s260-masked-half-denotes (table (car (s260-machine))) (a prior) (b prior) (clk 0) (rst 0)
         (skip *s260-rx-delay*) (input-mask *s260-rx-pin*) (prior-mask nil) (bindings nil)))
    :in-theory (union-theories '(s260-next-half (:e svarlist-p) (:e subsetp-equal) (:e member-equal) svex-envs-agree-except-refl
      s260-binding-agrees-p (:e atom) (:e consp)) (theory 'minimal-theory)))))
(defund s260-actual-reset-state (prior rx fixed)
 (s260-next-half (s260-next-half prior 0 0 rx fixed) 1 0 rx fixed))
(defthmd s260-reset-rise-may-retain-just-the-rx-pin
 (svex-envs-agree-except *s260-rx-delay* (s260-actual-reset-state prior rx1 fixed) (s260-actual-reset-state prior rx2 fixed))
 :hints (("Goal" :use (s260-reset-rx-support-checked s260-reset-low-may-retain-just-the-rx-pin
      (:instance s260-masked-half-denotes (table (car (s260-machine))) (a (s260-next-half prior 0 0 rx1 fixed)) (b (s260-next-half prior 0 0 rx2 fixed)) (clk 1) (rst 0)
         (skip *s260-rx-delay*) (input-mask *s260-rx-pin-and-delay*) (prior-mask *s260-rx-delay*) (bindings *s260-reset-rise-inputs*)))
    :expand ((:free (mid rx) (s260-next-half mid 1 0 rx fixed)))
    :in-theory (union-theories '(s260-actual-reset-state (:e svarlist-p) (:e subsetp-equal) (:e member-equal) s260-agreement-at-reset-rise) (theory 'minimal-theory)))))
(defthmd s260-actual-reset-has-markers
 (s260-binding-agrees-p *s260-following-low-inputs* (s260-driving-env (s260-actual-reset-state prior old-rx fixed) 0 rst rx fixed))
 :hints (("Goal" :in-theory (union-theories '(s260-actual-reset-state s260-agreement-on-next-low-phase) (theory 'minimal-theory)))))
; At the next low phase even the saved pad is overwritten. Both the full
; next state and all instrumented contacts agree before the next rise.
(defthmd s260-first-following-low-is-independent-of-first-rx
 (let ((a (s260-driving-env (s260-actual-reset-state prior rx1 fixed) 0 rst rx fixed))
       (b (s260-driving-env (s260-actual-reset-state prior rx2 fixed) 0 rst rx fixed)))
  (and (equal (svex-alist-eval (car (s260-machine)) a) (svex-alist-eval (car (s260-machine)) b))
       (equal (svex-alist-eval (s260-instrumented-ports) a) (svex-alist-eval (s260-instrumented-ports) b))))
 :hints (("Goal" :use (s260-reset-rx-support-checked s260-reset-rise-may-retain-just-the-rx-pin
       (:instance s260-masked-half-denotes (table (car (s260-machine))) (a (s260-actual-reset-state prior rx1 fixed)) (b (s260-actual-reset-state prior rx2 fixed))
          (clk 0) (rx1 rx) (rx2 rx) (skip nil) (input-mask *s260-rx-delay*) (prior-mask *s260-rx-delay*) (bindings *s260-following-low-inputs*))
       (:instance s260-masked-half-denotes (table (s260-instrumented-ports)) (a (s260-actual-reset-state prior rx1 fixed)) (b (s260-actual-reset-state prior rx2 fixed))
          (clk 0) (rx1 rx) (rx2 rx) (skip nil) (input-mask *s260-rx-delay*) (prior-mask *s260-rx-delay*) (bindings *s260-following-low-inputs*)))
   :in-theory (union-theories '((:e svarlist-p) (:e subsetp-equal) s260-actual-reset-has-markers) (theory 'minimal-theory)))))
(defthmd s260-next-sampled-edge-forgets-first-rx
 (equal (s260-instrumented-rise (s260-actual-reset-state prior rx1 fixed) pins fixed)
        (s260-instrumented-rise (s260-actual-reset-state prior rx2 fixed) pins fixed))
 :hints (("Goal" :use ((:instance s260-first-following-low-is-independent-of-first-rx (rst (car pins)) (rx (cadr pins))))
         :in-theory (union-theories '(s260-instrumented-rise) (theory 'minimal-theory)))))
(defthmd s260-observed-suffix-forgets-first-rx
 (equal (s260-observed-trace history (s260-actual-reset-state prior rx1 fixed) fixed edge ghost)
        (s260-observed-trace history (s260-actual-reset-state prior rx2 fixed) fixed edge ghost))
 :hints (("Goal" :use ((:instance s260-next-sampled-edge-forgets-first-rx (pins (car history))))
    :expand ((:free (st) (s260-observed-trace history st fixed edge ghost))) :in-theory (theory 'minimal-theory))))
(defthmd s260-instrumented-reset-state
 (equal (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed)) (s260-actual-reset-state prior rx fixed))
 :hints (("Goal" :in-theory (union-theories '(s260-instrumented-rise s260-actual-reset-state s260-next-half mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-first-reset-rx-cannot-change-any-v2-record
 (equal (s260-observed-trace (cons (list 0 rx1) history) prior fixed edge ghost)
        (s260-observed-trace (cons (list 0 rx2) history) prior fixed edge ghost))
 :hints (("Goal" :use ((:instance stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner (rx rx1))
        (:instance stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner (rx rx2))
        (:instance s260-observed-suffix-forgets-first-rx (edge (1+ (nfix edge))) (ghost nil)))
      :expand ((:free (p) (s260-observed-trace (cons p history) prior fixed edge ghost)))
      :in-theory (union-theories '(s260-instrumented-reset-state mv-nth (:e zp) endp atom car-cons cdr-cons (:e consp)) (theory 'minimal-theory))))
 :rule-classes nil)
