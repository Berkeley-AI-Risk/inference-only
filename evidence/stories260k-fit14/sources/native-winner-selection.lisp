; The actual winning index travels through the original native board once
; per rising edge, from the operand pins at age two to the service winner at
; age seven. The two-stage winner computation is independent of the state
; of unrelated datapath registers, including unknown bits in those registers.
(in-package "SV")

(include-book "native-winner-command" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (value-triple (acl2::tshell-ensure)))

(local
 (defthmd s14-winner-if-different-meaning
 (equal (svex-eval (s14-winner-if-different control value sample wanted) env)
       (if (and (equal (svex-eval control env) (svex-eval value env))
                (not (equal (svex-eval sample env) (svex-eval wanted env)))) 1 0))
 :hints (("Goal" :in-theory (enable s14-winner-if-different s14-public-limit-term
            svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-bitnot 4vec-bitand 4vec-concat bool->vec)))))

(local (defthm s14-winner-empty-mask-is-unrestricted (svex-env-boolmasks-ok env nil) :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(local
 (defthmd s14-winner-low-projections-are-native-half-clock
  (equal (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
     (svex-eval (s14-winner-prerise-pin-term name) (s14-public-native-base rst rx prior)))
  :hints (("Goal" :cases ((svex-lookup name (cadr (s14-machine-tables))))
    :in-theory (union-theories '(s14-native-half-clock s14-public-native-base s14-public-base-env
         s14-winner-prerise-pin-term svex-env-lookup-of-svex-alist-eval
         svex-rewrite-top-correct svex-eval-of-svex-compose svex-alist-eval
         svex-eval-of-quoted (:e svex-quote) (:e svex-kind) (:e svex-quote->val)
         (:e svar-p) (:e svex-alist-eval) (:e svex-eval) binary-append
         car-cons cdr-cons mv-nth (:e mv-nth) (:e zp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-winner-bus-projection-is-the-physical-d-port
  (equal (s14-winner-sampled-bus pins (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
         (svex-eval (s14-winner-prerise-bits-term pins) (s14-public-native-base rst rx prior)))
  :hints (("Goal" :induct (len pins)
    :in-theory (e/d (s14-winner-sampled-bus s14-winner-prerise-bits-term
            s14-winner-low-projections-are-native-half-clock svex-eval svexlist-eval svex-apply)
      (4vec-concat s14-native-half-clock s14-public-native-base s14-winner-prerise-pin-term svex-env-lookup))))))

(local
 (defthmd s14-winner-old-register-ignores-input-pins
   (implies (and (not (equal (svar-fix key) "service_rst_n"))
                 (not (equal (svar-fix key) "uart_rx_d")))
     (equal (svex-env-lookup key (list* (cons "service_rst_n" rst) (cons "uart_rx_d" rx) tail))
            (svex-env-lookup key tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup) :do-not-induct t))))

(local (defthmd s14-winner-known-xor-zero
 (implies (integerp x) (equal (4vec-bitxor x x) 0))
 :hints (("Goal" :in-theory (enable 4vec-bitxor 2vec-p 2vec 2vec->val 4vec->upper 4vec->lower)))))

(local (defthmd s14-winner-term-known-inputs-asserted
 (implies (integer-listp (svexlist-eval xs env))
          (equal (svex-eval (s14-winner-and-terms (s14-winner-demand-known xs)) env) -1))
 :hints (("Goal" :induct (len xs) :in-theory (e/d (s14-winner-and-terms s14-winner-demand-known s14-winner-comparison
        svex-eval svexlist-eval svex-apply s14-winner-known-xor-zero 4vec-=== 4vec-equiv bool->vec integer-listp)
        (4vec-bitxor 4vec-bitand))))))

(local (defthmd s14-winner-caseeq-eval
 (equal (svex-eval (s14-winner-comparison x y) env)
        (if (equal (svex-eval x env) (svex-eval y env)) -1 0))
 :hints (("Goal" :in-theory (enable s14-winner-comparison svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv bool->vec)))))

(local (defthmd s14-winner-and-eval-cons
 (equal (svex-eval (s14-winner-and-terms (cons a tail)) env)
    (4vec-bitand (svex-eval a env) (svex-eval (s14-winner-and-terms tail) env)))
 :hints (("Goal" :in-theory (e/d (s14-winner-and-terms svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd s14-winner-or-two-eval
 (equal (svex-eval (svex-call 'bitor (list a b)) env)
    (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))

(local (defthmd s14-winner-and-empty-eval
 (equal (svex-eval (s14-winner-and-terms nil) env) -1)
 :hints (("Goal" :in-theory (enable s14-winner-and-terms svex-eval)))))

(local (defthm s14-winner-eval-nth-field
 (implies (and (natp n) (< n (len terms)))
   (equal (svex-eval (nth n terms) env) (nth n (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth n terms) :in-theory (enable nth svexlist-eval)))))

(local (defthm s14-winner-field-count (equal (len (s14-snapshot-field-equations)) 22)))

(local (defthmd s14-winner-command-fields-are-original-contacts
 (equal (s14-winner-native-command-fields prior rst rx)
        (s14-winner-public-words (s14-public-native-base rst rx prior)))
 :hints (("Goal" :in-theory (union-theories
    '(s14-winner-native-command-fields s14-winner-public-words s14-winner-low-projections-are-native-half-clock)
    (theory 'minimal-theory))))))

(defun s14-winner-reg-low-nine () (s14-public-previous-term '(unused ("core" . "simple_value") 9)))

(defun s14-winner-issue-guard-term (site age)
 (let* ((p (s14-snapshot-field-equations)) (pc (nth 11 p)) (clk (nth 12 p)) (busy (nth 9 p)) (fault (nth 10 p)) (rst (nth 7 p))
        (permit (s14-winner-prerise-pin-term "chip/service/n216_7")))
   (s14-winner-and-terms (list (s14-winner-comparison pc site) (s14-winner-comparison clk age)
      (s14-winner-comparison busy 1) (s14-winner-comparison fault 0) (s14-winner-comparison rst 1) (s14-winner-comparison permit 1)))))

(defun s14-winner-wire-names (raw i width)
 (declare (xargs :measure (nfix (- (nfix width) (nfix i)))))
 (if (or (not (natp i)) (not (natp width)) (>= i width)) nil
   (cons (concatenate 'string "chip/service/core/" raw "[" (str::nat-to-dec-string i) "]")
         (s14-winner-wire-names raw (1+ i) width))))

(defun s14-winner-fetched-word-terms ()
 (list (s14-winner-prerise-bits-term (s14-winner-wire-names "logit_q" 0 40))
       (s14-winner-prerise-bits-term (s14-winner-wire-names "best_operand" 0 48))
       (s14-winner-prerise-bits-term (s14-winner-wire-names "weight_ii" 0 9))
       (s14-winner-prerise-bits-term (s14-winner-wire-names "winner_operand" 0 9))))

(defun s14-winner-argmax-expected (words)
 (svex-call '? (list (svex-call '< (list (svex-call 'signx (list 48 (cadr words))) (svex-call 'signx (list 40 (car words)))))
       (caddr words) (cadddr words))))

(defun s14-winner-fast-form () (s14-public-risen-term '(unused ("core" . "simple_value") 9)))

(defun s14-winner-argmax-guard ()
 (s14-winner-and-terms (cons (s14-winner-issue-guard-term 102 2) (s14-winner-demand-known (s14-winner-fetched-word-terms)))))

(defun s14-winner-marked (key choices)
 (if (endp choices) 0
  (svex-call 'bitor (list (s14-winner-comparison key (car choices)) (s14-winner-marked key (cdr choices))))))

(defun s14-winner-fast-hold-guard ()
 (let ((p (s14-snapshot-field-equations)))
  (s14-winner-and-terms (list (s14-winner-marked (nth 11 p) '(101 102))
                              (s14-winner-marked (nth 12 p) '(3 4 5 6))))))

(defun s14-winner-equality-test (g a b)
 (svex-rewrite-top (s14-winner-if-different g -1 a b)))

(local
 (defthmd s14-winner-checked-data-test
  (implies (and (equal (svex-eval g env) -1)
         (s14-snapshot-verified-proof (s14-winner-equality-test g a b) nil proof))
    (equal (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :use ((:instance s14-winner-if-different-meaning (control g) (value -1) (sample a) (wanted b))
       (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
           (term (s14-winner-equality-test g a b)) (bools nil)))
    :in-theory (union-theories '(s14-winner-equality-test svex-rewrite-top-correct s14-winner-empty-mask-is-unrestricted
        (:e svar-boolmasks-p) (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted)
     (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-winner-collect-data-test (name gf af bf g a b)
 (declare (xargs :mode :program))
 (let* ((m (s14-winner-equality-test g a b)) (cert (s14-snapshot-checked-region-certificate m nil)))
 `(defthmd ,name
   (implies (equal (svex-eval ,gf env) -1) (equal (svex-eval ,af env) (svex-eval ,bf env)))
   :hints (("Goal" :use ((:instance s14-winner-checked-data-test (g ,gf) (a ,af) (b ,bf) (proof ',cert)))
      :in-theory (union-theories '((:e s14-winner-equality-test) (:e s14-snapshot-verified-proof)
          (:e s14-winner-fast-form) (:e s14-winner-reg-low-nine) (:e s14-winner-issue-guard-term)
          (:e s14-winner-argmax-guard) (:e s14-winner-fetched-word-terms) (:e s14-winner-argmax-expected)
          (:e s14-winner-fast-hold-guard) (:e svex-call) (:e s14-winner-prerise-pin-term)
          (:e s14-winner-prerise-bits-term) (:e s14-winner-comparison)) (theory 'minimal-theory)) :do-not-induct t)))))

(defmacro s14-winner-check-fast-case (name g a b)
 `(make-event (value (s14-winner-collect-data-test ',name ',g ',a ',b ,g ,a ,b))))

(s14-winner-check-fast-case s14-winner-zero-on-native-issue (s14-winner-issue-guard-term 101 2) (s14-winner-fast-form) 0)

(s14-winner-check-fast-case s14-winner-argmax-on-native-issue (s14-winner-argmax-guard) (s14-winner-fast-form)
   (s14-winner-argmax-expected (s14-winner-fetched-word-terms)))

(s14-winner-check-fast-case s14-winner-fast-data-holds-before-write (s14-winner-fast-hold-guard)
   (s14-winner-fast-form) (s14-winner-reg-low-nine))

(s14-winner-check-fast-case s14-winner-selected-physical-result-is-prior-fast-data
   (s14-winner-comparison (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*) 1)
   (s14-winner-prerise-bits-term *s14-winner-data-contact-names*)
   (svex-call 'unfloat (list (s14-winner-reg-low-nine))))

(defun s14-winner-live-at (p site age)
 (and (eql (nth 0 p) site) (eql (nth 1 p) age) (eql (nth 2 p) 1) (eql (nth 3 p) 0)
      (eql (nth 4 p) 1) (eql (nth 5 p) 1)))

(local (defthm s14-winner-integer-terms-mean-their-values (implies (integerp x) (equal (svex-eval x env) x)) :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val svex-fix 4vec-p 4vec-fix)))))

(local (defthmd s14-winner-site-guard-evaluation
 (implies (and (unsigned-byte-p 8 site) (unsigned-byte-p 7 age))
  (equal (svex-eval (s14-winner-issue-guard-term site age) env)
      (if (s14-winner-live-at (s14-winner-public-words env) site age) -1 0)))
 :hints (("Goal" :in-theory (union-theories
   '(s14-winner-issue-guard-term s14-winner-live-at s14-winner-public-words s14-snapshot-board-fields
     s14-winner-eval-nth-field s14-winner-field-count s14-winner-and-eval-cons s14-winner-and-empty-eval
     s14-winner-caseeq-eval nth car-cons cdr-cons (:e zp) (:e binary-+) (:e natp) (:e <) (:e nth)
     (:e equal) (:e 4vec-bitand) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
     s14-winner-integer-terms-mean-their-values unsigned-byte-p integer-range-p)
   (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-winner-member-decode-eval
 (implies (integer-listp lst)
  (equal (svex-eval (s14-winner-marked key lst) env)
    (if (member-equal (svex-eval key env) lst) -1 0)))
 :hints (("Goal" :induct (len lst) :in-theory
   (union-theories '(len s14-winner-marked s14-winner-or-two-eval s14-winner-caseeq-eval member-equal integer-listp endp
       svex-eval-of-quoted s14-winner-integer-terms-mean-their-values (:e 4vec-bitor) (:e integerp) (:e equal) (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))))))

(local (defthmd s14-winner-fast-hold-guard-decode
 (equal (svex-eval (s14-winner-fast-hold-guard) env)
   (let ((p (s14-winner-public-words env)))
    (if (and (member-equal (nth 0 p) '(101 102)) (member-equal (nth 1 p) '(3 4 5 6))) -1 0)))
 :hints (("Goal" :in-theory (union-theories
  '(s14-winner-fast-hold-guard s14-winner-and-empty-eval s14-winner-and-eval-cons s14-winner-member-decode-eval
    s14-winner-public-words s14-snapshot-board-fields s14-winner-eval-nth-field s14-winner-field-count
    nth car-cons cdr-cons (:e zp) (:e binary-+) (:e natp) (:e nth) (:e <) (:e integer-listp)
    (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-winner-fast-low (prior)
 (4vec-concat 9 (svex-env-lookup (s14-public-register-key '("core" . "simple_value")) prior) 0))

(local (defthmd s14-winner-before-fast-low
 (equal (svex-eval (s14-winner-reg-low-nine) env) (s14-winner-fast-low env))
 :hints (("Goal" :in-theory (e/d ((:e s14-winner-reg-low-nine) (:e s14-public-register-key) s14-winner-fast-low
          svex-eval svexlist-eval svex-apply) (4vec-concat svex-env-lookup))))))

(local (defthmd s14-winner-before-fast-is-from-original-prior
 (equal (s14-winner-fast-low (s14-public-native-base rst rx prior)) (s14-winner-fast-low prior))
 :hints (("Goal" :in-theory (union-theories
  '(s14-winner-fast-low s14-public-native-base s14-public-base-env s14-winner-old-register-ignores-input-pins
    svex-env-lookup-of-append (:e s14-public-register-key) (:e svar-fix) (:e s14-machine-tables)
    (:e svar-p) (:e equal) (:e svex-env-boundp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-winner-limit-nine-eval
 (equal (svex-eval (s14-public-limit-term 9 a) env) (4vec-concat 9 (svex-eval a env) 0))
 :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply) (4vec-concat))))))

(local (defthmd s14-winner-after-fast-is-the-actual-next-register
 (implies (and (bitp rst) (bitp rx))
   (equal (svex-eval (s14-winner-fast-form) (s14-public-native-base rst rx prior))
          (s14-winner-fast-low (s14-public-native-high prior rst rx))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name '("core" . "simple_value"))))
   :in-theory (union-theories '(s14-winner-fast-form s14-public-risen-term s14-winner-limit-nine-eval
           s14-winner-fast-low (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-winner-native-issue-words (prior rst rx)
 (b* (((mv & pre) (s14-native-half-clock prior 0 rst rx nil)))
  (list (s14-winner-sampled-bus (s14-winner-wire-names "logit_q" 0 40) pre)
        (s14-winner-sampled-bus (s14-winner-wire-names "best_operand" 0 48) pre)
        (s14-winner-sampled-bus (s14-winner-wire-names "weight_ii" 0 9) pre)
        (s14-winner-sampled-bus (s14-winner-wire-names "winner_operand" 0 9) pre))))

(local (defthmd s14-winner-issue-words-are-the-separate-physical-pins
 (equal (s14-winner-native-issue-words prior rst rx)
        (svexlist-eval (s14-winner-fetched-word-terms) (s14-public-native-base rst rx prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-winner-native-issue-words s14-winner-bus-projection-is-the-physical-d-port
    s14-winner-fetched-word-terms svexlist-eval car-cons cdr-cons (:e consp) (:e svexlist-eval)) (theory 'minimal-theory))))))

(defun s14-winner-signed-argmax (w)
 (if (< (logext 48 (nth 1 w)) (logext 40 (nth 0 w))) (nth 2 w) (nth 3 w)))

(local (defthmd s14-winner-low-one-and-select
 (implies (integer-listp (svexlist-eval (list a b c d) env))
  (equal (svex-eval (s14-winner-argmax-expected (list a b c d)) env)
         (s14-winner-signed-argmax (svexlist-eval (list a b c d) env))))
 :hints (("Goal" :in-theory (e/d (s14-winner-argmax-expected s14-winner-signed-argmax
           svex-eval svexlist-eval svex-apply 4vec-sign-ext 4vec-< 4vec-? 4vec-?* 3vec-? 2vec-p 2vec->val
           bool->vec 4vec->upper 4vec->lower 4vec integer-listp nth)
        (logext)) :do-not-induct t))))

(local (defthmd s14-winner-expected-from-all-original-words
 (implies (integer-listp (svexlist-eval (s14-winner-fetched-word-terms) env))
  (equal (svex-eval (s14-winner-argmax-expected (s14-winner-fetched-word-terms)) env)
       (s14-winner-signed-argmax (svexlist-eval (s14-winner-fetched-word-terms) env))))
 :hints (("Goal" :in-theory (union-theories '(s14-winner-fetched-word-terms s14-winner-low-one-and-select)
                (theory 'minimal-theory))))))

(local (defthmd s14-winner-argmax-guard-when-live
 (implies (and (s14-winner-live-at (s14-winner-public-words env) 102 2)
               (integer-listp (svexlist-eval (s14-winner-fetched-word-terms) env)))
   (equal (svex-eval (s14-winner-argmax-guard) env) -1))
 :hints (("Goal" :in-theory (union-theories '(s14-winner-argmax-guard s14-winner-and-eval-cons
    s14-winner-site-guard-evaluation s14-winner-term-known-inputs-asserted (:e unsigned-byte-p)
    (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))))))

(defthmd s14-real-pc101-and-102-issue-their-exact-native-fast-result
 (let* ((p (s14-winner-native-command-fields prior rst rx))
        (w (s14-winner-native-issue-words prior rst rx)))
  (implies (and (bitp rst) (bitp rx) (member-equal site '(101 102)) (s14-winner-live-at p site 2)
              (implies (equal site 102) (integer-listp w)))
     (equal (s14-winner-fast-low (s14-public-native-high prior rst rx)) (if (eql site 101) 0 (s14-winner-signed-argmax w)))))
 :hints (("Goal" :cases ((equal site 101))
   :use ((:instance s14-winner-zero-on-native-issue (env (s14-public-native-base rst rx prior)))
     (:instance s14-winner-argmax-on-native-issue (env (s14-public-native-base rst rx prior)))
     (:instance s14-winner-after-fast-is-the-actual-next-register)
     (:instance s14-winner-expected-from-all-original-words (env (s14-public-native-base rst rx prior))))
   :in-theory (union-theories '(s14-winner-command-fields-are-original-contacts
       s14-winner-issue-words-are-the-separate-physical-pins s14-winner-argmax-guard-when-live
       s14-winner-site-guard-evaluation member-equal (:e unsigned-byte-p) (:e svex-kind)
       (:e svex-quote->val) svex-eval-of-quoted (:e equal) (:e consp) (:e car) (:e cdr))
       (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-real-pc101-and-102-keep-fast-data-for-every-intermediate-clock
 (let ((p (s14-winner-native-command-fields prior rst rx)))
  (implies (and (bitp rst) (bitp rx) (member-equal (nth 0 p) '(101 102)) (member-equal (nth 1 p) '(3 4 5 6)))
    (equal (s14-winner-fast-low (s14-public-native-high prior rst rx)) (s14-winner-fast-low prior))))
 :hints (("Goal" :use ((:instance s14-winner-fast-data-holds-before-write (env (s14-public-native-base rst rx prior)))
      s14-winner-after-fast-is-the-actual-next-register)
      :in-theory (union-theories '(s14-winner-command-fields-are-original-contacts s14-winner-fast-hold-guard-decode
          s14-winner-before-fast-low s14-winner-before-fast-is-from-original-prior)
         (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-winner-floating-zero-one-remain-binary
 (equal (svex-eval (svex-call 'unfloat (list x)) env) (3vec-fix (svex-eval x env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (3vec-fix))))))

(local (defthmd s14-winner-finite-binary-value-does-not-float
 (implies (integerp x) (equal (3vec-fix x) x))
 :hints (("Goal" :in-theory (enable 3vec-fix 4vec 4vec->upper 4vec->lower)))))

(local (defthmd s14-winner-live-store-is-qualified
 (implies (and (member-equal site '(101 102)) (s14-winner-live-at p site 7))
    (and (s14-winner-public-domain p) (equal (s14-winner-public-gate p) 1)))
 :hints (("Goal" :in-theory (enable member-equal s14-winner-public-domain s14-winner-public-gate
     s14-winner-digital-gate s14-winner-live-at)))))

(defthmd s14-real-winner-store-publishes-its-prior-fast-register
 (let ((p (s14-winner-native-command-fields prior rst rx)))
  (implies (and (bitp rst) (bitp rx) (member-equal site '(101 102)) (s14-winner-live-at p site 7))
     (equal (svex-env-lookup (s14-public-register-key "winner") (s14-public-native-high prior rst rx))
        (3vec-fix (s14-winner-fast-low prior)))))
 :hints (("Goal" :use ((:instance s14-winner-live-store-is-qualified (p (s14-winner-native-command-fields prior rst rx)))
      (:instance s14-winner-selected-physical-result-is-prior-fast-data (env (s14-public-native-base rst rx prior)))
      s14-fitted-winner-updates-from-actual-result-at-the-two-stores-and-frames-all-other-clocks
      s14-fitted-winner-writes-only-on-pc101-or-pc102-age-seven-with-live-permit)
    :in-theory (union-theories '(s14-winner-low-projections-are-native-half-clock
       s14-winner-bus-projection-is-the-physical-d-port s14-winner-caseeq-eval
       s14-winner-floating-zero-one-remain-binary s14-winner-before-fast-low
       s14-winner-before-fast-is-from-original-prior svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal))
      (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-winner-drive (prior pins)
 (if (endp pins) prior
   (s14-winner-drive (s14-public-native-high prior (caar pins) (cadar pins)) (cdr pins))))

(defun s14-winner-known-pins (pin) (and (bitp (car pin)) (bitp (cadr pin))))

(defun s14-winner-ordered-middle (site age prior pins)
 (declare (xargs :measure (len pins) :hints (("Goal" :in-theory (enable len) :do-not '(preprocess)))))
 (if (endp pins) (eql age 7)
   (let* ((rst (caar pins)) (rx (cadar pins)) (p (s14-winner-native-command-fields prior rst rx)))
    (and (s14-winner-ordered-middle site (1+ (nfix age)) (s14-public-native-high prior rst rx) (cdr pins))
         (s14-winner-known-pins (car pins)) (member-equal site '(101 102)) (equal (nth 0 p) site)
         (member-equal age '(3 4 5 6)) (equal (nth 1 p) age)))))

(local (defthmd s14-winner-middle-retains-the-original-fast-word
 (implies (s14-winner-ordered-middle site age prior pins)
   (equal (s14-winner-fast-low (s14-winner-drive prior pins)) (s14-winner-fast-low prior)))
 :hints (("Goal" :induct (s14-winner-ordered-middle site age prior pins)
  :in-theory (union-theories '(s14-winner-ordered-middle s14-winner-known-pins s14-winner-drive
    s14-real-pc101-and-102-keep-fast-data-for-every-intermediate-clock) (theory 'minimal-theory))))))

(local (defthmd s14-winner-drive-concatenated-clocks
 (equal (s14-winner-drive initial (append a b)) (s14-winner-drive (s14-winner-drive initial a) b))
 :hints (("Goal" :induct (s14-winner-drive initial a)
   :in-theory (union-theories '(s14-winner-drive binary-append endp car-cons cdr-cons (:e consp)) (theory 'minimal-theory))))))

(defun s14-winner-six-physical-clocks (initial site issue mid store)
 (let* ((after-issue (s14-public-native-high initial (car issue) (cadr issue)))
        (before-store (s14-winner-drive after-issue mid)))
  (and (member-equal site '(101 102)) (s14-winner-known-pins issue) (s14-winner-known-pins store)
       (s14-winner-live-at (s14-winner-native-command-fields initial (car issue) (cadr issue)) site 2)
       (s14-winner-ordered-middle site 3 after-issue mid)
       (s14-winner-live-at (s14-winner-native-command-fields before-store (car store) (cadr store)) site 7))))

(local (defthmd s14-winner-four-operand-fields
 (implies (and (integer-listp (s14-winner-native-issue-words prior rst rx)))
   (integerp (s14-winner-signed-argmax (s14-winner-native-issue-words prior rst rx))))
 :hints (("Goal" :in-theory (e/d (s14-winner-native-issue-words s14-winner-signed-argmax integer-listp)
      (s14-native-half-clock s14-winner-sampled-bus s14-winner-wire-names logext))))))

(defthmd s14-winner-six-real-clock-history-publishes-exact-zero-or-the-logit-argmax
 (let ((words (s14-winner-native-issue-words initial (car issue) (cadr issue)))
       (final (s14-winner-drive initial (cons issue (append mid (list store))))))
  (implies (and (s14-winner-six-physical-clocks initial site issue mid store)
        (implies (eql site 102) (integer-listp words)))
   (equal (svex-env-lookup (s14-public-register-key "winner") final)
     (if (eql site 101) 0 (s14-winner-signed-argmax words)))))
 :hints (("Goal" :cases ((equal site 101))
   :use ((:instance s14-real-pc101-and-102-issue-their-exact-native-fast-result
             (prior initial) (rst (car issue)) (rx (cadr issue)))
         (:instance s14-winner-middle-retains-the-original-fast-word (age 3)
             (prior (s14-public-native-high initial (car issue) (cadr issue))) (pins mid))
         (:instance s14-real-winner-store-publishes-its-prior-fast-register
             (prior (s14-winner-drive (s14-public-native-high initial (car issue) (cadr issue)) mid))
             (rst (car store)) (rx (cadr store)))
         (:instance s14-winner-drive-concatenated-clocks (initial (s14-public-native-high initial (car issue) (cadr issue)))
             (a mid) (b (list store)))
         (:instance s14-winner-four-operand-fields (prior initial) (rst (car issue)) (rx (cadr issue))))
   :in-theory (union-theories '(s14-winner-six-physical-clocks s14-winner-known-pins
      s14-winner-finite-binary-value-does-not-float s14-winner-drive
      member-equal car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e 3vec-fix) (:e equal) (:e consp))
      (theory 'minimal-theory)) :do-not-induct t)))
