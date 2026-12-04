(in-package "SV")
(include-book "native-arithmetic-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-fitted-b-operand-field* '(nil ("core" . "b_operand") 64))

(defund s14-fitted-b-prior (prior)
  (4vec-concat 64 (svex-env-lookup (s14-public-register-key (cadr *s14-fitted-b-operand-field*)) prior) 0))

(defconst *s14-rotary-b-hold-edges*
  '((28 . 2) (28 . 3) (28 . 4) (28 . 5) (28 . 6) (28 . 7) (29 . 0) (29 . 1)
    (36 . 2) (36 . 3) (36 . 4) (36 . 5) (36 . 6) (36 . 7)
    (37 . 0) (37 . 1) (37 . 2) (37 . 3) (37 . 4) (37 . 5) (37 . 6) (37 . 7)
    (38 . 0) (38 . 1) (38 . 2) (38 . 3) (38 . 4) (38 . 5) (38 . 6) (38 . 7)
    (39 . 0) (39 . 1) (39 . 2) (39 . 3) (39 . 4) (39 . 5) (39 . 6) (39 . 7)))

(defun s14-rotary-b-hold-control (edges)
  (if (endp edges) 0
    (svex-call 'bitor (list (s14-arithmetic-live-at (caar edges) (cdar edges))
                            (s14-rotary-b-hold-control (cdr edges))))))

(defund s14-rotary-b-hold-guard ()
  (s14-arithmetic-and
   (list (s14-rotary-b-hold-control *s14-rotary-b-hold-edges*)
         (s14-arithmetic-known-word (s14-arithmetic-source-word "b")))))

(defund s14-rotary-b-hold-error ()
  (s14-arithmetic-select (s14-rotary-b-hold-guard)
    (s14-public-bit-difference (s14-public-risen-term *s14-fitted-b-operand-field*)
                               (s14-arithmetic-source-word "b")) 0))

(local (defthmd s14-rotary-check-with-no-external-data-typing
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
    :in-theory (enable svex-env-check-boolmasks)))))

(make-event
 (let* ((a (s14-arithmetic-source-word "b"))
        (b (s14-public-previous-term *s14-fitted-b-operand-field*))
        (proof (s14-public-proof-for-difference (s14-public-bit-difference a b) nil)))
   (value `(defthmd s14-real-B-operand-contact-comes-from-the-delayed-B-register
     (equal (svex-eval (s14-arithmetic-source-word "b") env)
            (svex-eval (s14-public-previous-term *s14-fitted-b-operand-field*) env))
     :hints (("Goal"
       :use ((:instance s14-public-verified-outputs-agree
          (lhs (s14-arithmetic-source-word "b"))
          (rhs (s14-public-previous-term *s14-fitted-b-operand-field*)) (masks nil) (proof ',proof)))
       :in-theory (union-theories '(s14-rotary-check-with-no-external-data-typing
          (:e s14-arithmetic-source-word) (:e s14-public-previous-term)
          (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))

(make-event
 (let* ((error (s14-rotary-b-hold-error)) (proof (s14-public-proof-for-difference error nil)))
   (value `(defthmd s14-rotary-B-operand-hold-refutation
     (equal (svex-eval (s14-rotary-b-hold-error) env) 0)
     :hints (("Goal"
       :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
              (term (s14-rotary-b-hold-error)) (bools nil) (proof ',proof)))
       :in-theory (union-theories '(s14-rotary-check-with-no-external-data-typing
          (:e s14-rotary-b-hold-error) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))

(local (defthmd s14-rotary-controlled-and-evaluation
  (implies (and (bitp (svex-eval x env)) (bitp (svex-eval y env)))
    (equal (svex-eval (svex-call 'bitand (list x y)) env)
           (if (and (equal (svex-eval x env) 1) (equal (svex-eval y env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply 4vec-bitand)))))

(local (defthmd s14-rotary-controlled-or-evaluation
  (implies (and (bitp (svex-eval x env)) (bitp (svex-eval y env)))
    (equal (svex-eval (svex-call 'bitor (list x y)) env)
           (if (or (equal (svex-eval x env) 1) (equal (svex-eval y env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply 4vec-bitor)))))

(local (defthmd s14-rotary-phase-tests-are-bits
  (bitp (svex-eval (s14-arithmetic-live-at pc age) env))
  :hints (("Goal" :in-theory (union-theories
       '(s14-arithmetic-live-at s14-arithmetic-and s14-arithmetic-eval-case-equal
         s14-rotary-controlled-and-evaluation bitp
         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
         car-cons cdr-cons (:e endp)) (theory 'minimal-theory))))))

(local (defthmd s14-rotary-phase-check-collects-the-live-edges
  (and (bitp (svex-eval (s14-rotary-b-hold-control edges) env))
       (implies (and (member-equal (cons pc age) edges)
                     (equal (svex-eval (s14-arithmetic-live-at pc age) env) 1))
         (equal (svex-eval (s14-rotary-b-hold-control edges) env) 1)))
  :hints (("Goal" :induct (len edges)
    :in-theory (union-theories '((:induction len) s14-rotary-b-hold-control
         s14-rotary-phase-tests-are-bits s14-rotary-controlled-or-evaluation
         member-equal endp bitp car-cons cdr-cons
         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))))))

(local (defthmd s14-rotary-b-limit-eval
  (implies (natp width)
    (equal (svex-eval (s14-public-limit-term width term) env)
           (4vec-concat width (svex-eval term env) 0)))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval
                     svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-B-delay-variable-evaluation
  (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
  :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s14-B-delay-lookup-through-pin
  (equal (svex-env-lookup key (cons (cons pin value) rest))
         (if (equal (svar-fix key) pin) (4vec-fix value) (svex-env-lookup key rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(defthmd s14-fit14-B-operand-from-the-actual-prior-register
  (equal (svex-eval (s14-arithmetic-source-word "b") (s14-public-native-base rst rx prior))
         (s14-fitted-b-prior prior))
  :hints (("Goal" :use ((:instance s14-real-B-operand-contact-comes-from-the-delayed-B-register
                     (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-public-previous-term s14-rotary-b-limit-eval
                     s14-fitted-b-prior s14-B-delay-variable-evaluation
                     s14-public-native-base s14-public-base-env s14-B-delay-lookup-through-pin
                     svex-env-lookup-of-append (:e s14-public-register-key) (:e svar-fix)
                     (:e svex-env-boundp) (:e s14-machine-tables) (:e natp)
                     (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                   (theory 'minimal-theory))
    :do-not-induct t)))

(local (defthmd s14-rotary-b-next-value-is-the-actual-rising-register
  (implies (and (bitp rst) (bitp rx))
    (equal (svex-eval (s14-public-risen-term *s14-fitted-b-operand-field*)
                      (s14-public-native-base rst rx prior))
           (s14-fitted-b-prior (s14-public-native-high prior rst rx))))
  :hints (("Goal"
    :use ((:instance s14-public-fitted-register-on-the-real-rising-edge
       (name (cadr *s14-fitted-b-operand-field*))))
    :in-theory (union-theories '(s14-fitted-b-prior s14-public-risen-term s14-rotary-b-limit-eval
       (:e natp) (:e bitp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-even-rotary-operand-B-holds-across-each-interior-and-odd-entry-clock
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (member-equal (cons pc age) *s14-rotary-b-hold-edges*)
                  (equal (svex-eval (s14-arithmetic-live-at pc age) env) 1)
                  (integerp (s14-fitted-b-prior prior)))
      (equal (s14-fitted-b-prior (s14-public-native-high prior 1 rx))
             (s14-fitted-b-prior prior))))
  :hints (("Goal"
    :use ((:instance s14-rotary-B-operand-hold-refutation (env (s14-public-native-base 1 rx prior)))
          (:instance s14-rotary-phase-check-collects-the-live-edges
             (env (s14-public-native-base 1 rx prior)) (edges *s14-rotary-b-hold-edges*))
          (:instance s14-rotary-b-next-value-is-the-actual-rising-register (rst 1))
          (:instance s14-fit14-B-operand-from-the-actual-prior-register (rst 1)))
    :in-theory (union-theories '(s14-rotary-b-hold-error s14-rotary-b-hold-guard
      s14-arithmetic-and s14-arithmetic-eval-known-word s14-arithmetic-eval-case-select
      s14-rotary-controlled-and-evaluation s14-public-bit-difference-means-unequal
      (:e bitp) (:e equal) car-cons cdr-cons (:e endp)
      svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))
    :do-not-induct t)))

(defun s14-rotary-B-window-p (edges prior rx-bits)
  (declare (xargs :measure (acl2-count edges)))
  (if (endp edges) (endp rx-bits)
    (let* ((rx (car rx-bits)) (edge (car edges)))
      (and (s14-rotary-B-window-p (cdr edges) (s14-public-native-high prior 1 rx)
                                  (cdr rx-bits))
           (consp rx-bits) (consp edge) (bitp rx)
           (member-equal edge *s14-rotary-b-hold-edges*)
           (equal (svex-eval (s14-arithmetic-live-at (car edge) (cdr edge))
                             (s14-public-native-base 1 rx prior)) 1)))))

(local (defthmd s14-rotary-listed-edge-is-its-pc-and-age
  (implies (consp edge) (equal (cons (car edge) (cdr edge)) edge))))

(defthmd s14-B-operand-from-the-even-saturation-survives-the-real-odd-entry-history
  (implies (and (s14-rotary-B-window-p edges prior rx-bits)
                (integerp (s14-fitted-b-prior prior)))
    (equal (s14-fitted-b-prior (s14-native-arithmetic-history prior rx-bits))
           (s14-fitted-b-prior prior)))
  :hints (("Goal" :induct (s14-rotary-B-window-p edges prior rx-bits)
    :in-theory (union-theories '((:induction s14-rotary-B-window-p)
                     s14-rotary-B-window-p s14-native-arithmetic-history
                     s14-rotary-listed-edge-is-its-pc-and-age endp)
                   (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-even-rotary-operand-B-holds-across-each-interior-and-odd-entry-clock
           (pc (caar edges)) (age (cdar edges)) (rx (car rx-bits)))))))

(defund s14-rotary-even-issue-supplies-retained-b-p (pc prior edges even-rx issue-prior)
  (and (equal (car edges) (if (eql pc 29) '(28 . 2) '(36 . 2)))
       (consp even-rx)
       (integerp (svex-eval (s14-arithmetic-source-word "b")
                            (s14-public-native-base 1 (car even-rx) prior)))
       (s14-rotary-B-window-p edges prior even-rx)
       (equal issue-prior (s14-native-arithmetic-history prior even-rx))))

(defthmd s14-rotary-even-saturation-history-establishes-retained-B
  (implies (s14-rotary-even-issue-supplies-retained-b-p pc prior edges even-rx issue-prior)
    (integerp (svex-eval (s14-arithmetic-source-word "b")
                         (s14-public-native-base 1 issue-rx issue-prior))))
  :hints (("Goal" :use (
          (:instance s14-fit14-B-operand-from-the-actual-prior-register (rst 1) (rx (car even-rx)))
          (:instance s14-fit14-B-operand-from-the-actual-prior-register (rst 1) (rx issue-rx) (prior issue-prior))
          (:instance s14-B-operand-from-the-even-saturation-survives-the-real-odd-entry-history
                    (rx-bits even-rx)))
    :in-theory (union-theories '(s14-rotary-even-issue-supplies-retained-b-p) (theory 'minimal-theory))
    :do-not-induct t)))

; The same retained input can reach other fitted arithmetic muxes before
; the first rotary saturation. This invariant only reads the real B fetch
; enable and the selected B word when that enable is high.
(defund s14-B-fetch-enable ()
  (s14-arithmetic-pre-contact "chip/service/core/b_fetch"))

(defund s14-B-issue-input (capturep)
  (s14-public-previous-term
    (if capturep '(nil ("core" . "b_q") 64) *s14-fitted-b-operand-field*)))

(defund s14-B-fitted-clock-guard (capturep)
  (s14-arithmetic-and
    (list (s14-arithmetic-case-equal (s14-B-fetch-enable) (if capturep 1 0))
          (s14-arithmetic-known-word (s14-B-issue-input capturep)))))

(defund s14-B-fitted-clock-miter (capturep)
  (s14-arithmetic-select (s14-B-fitted-clock-guard capturep)
    (s14-public-bit-difference (s14-public-risen-term *s14-fitted-b-operand-field*)
                               (s14-B-issue-input capturep)) 0))

(defun s14-B-fitted-clock-event (capturep name)
  (declare (xargs :mode :program))
  (let ((proof (s14-public-proof-for-difference (s14-B-fitted-clock-miter capturep) nil)))
    `(defthmd ,name
       (equal (svex-eval (s14-B-fitted-clock-miter ,capturep) env) 0)
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                (term (s14-B-fitted-clock-miter ,capturep)) (bools nil) (proof ',proof)))
         :in-theory (union-theories '(s14-rotary-check-with-no-external-data-typing
             (:e s14-B-fitted-clock-miter) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
           (theory 'minimal-theory)) :do-not-induct t)))))

(make-event (value (s14-B-fitted-clock-event t 's14-B-fitted-fetch-is-its-own-selected-storage-word)))
(make-event (value (s14-B-fitted-clock-event nil 's14-B-fitted-nonfetch-holds-its-retained-word)))

(defund s14-B-selected-fetch-history-p (prior reset-rx)
  (if (endp reset-rx) t
    (let* ((rst (caar reset-rx)) (rx (cadar reset-rx))
           (env (s14-public-native-base rst rx prior))
           (ce (svex-eval (s14-B-fetch-enable) env)))
      (and (s14-B-selected-fetch-history-p (s14-public-native-high prior rst rx) (cdr reset-rx))
           (bitp rst) (bitp rx) (bitp ce)
           (implies (equal ce 1) (integerp (svex-eval (s14-B-issue-input t) env)))))))

(defun s14-B-history-actual-state (prior reset-rx)
  (if (endp reset-rx) prior
    (s14-B-history-actual-state
      (s14-public-native-high prior (caar reset-rx) (cadar reset-rx)) (cdr reset-rx))))

(local (defthmd s14-B-hold-input-is-the-actual-prior-register
  (equal (svex-eval (s14-B-issue-input nil) (s14-public-native-base rst rx prior))
         (s14-fitted-b-prior prior))
  :hints (("Goal"
    :use ((:instance s14-real-B-operand-contact-comes-from-the-delayed-B-register
                       (env (s14-public-native-base rst rx prior)))
          s14-fit14-B-operand-from-the-actual-prior-register)
    :in-theory (union-theories '(s14-B-issue-input) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-B-known-word-through-the-real-edge
  (let* ((env (s14-public-native-base rst rx prior))
         (ce (svex-eval (s14-B-fetch-enable) env)))
    (implies (and (bitp rst) (bitp rx) (bitp ce)
                  (integerp (s14-fitted-b-prior prior))
                  (implies (equal ce 1) (integerp (svex-eval (s14-B-issue-input t) env))))
      (integerp (s14-fitted-b-prior (s14-public-native-high prior rst rx)))))
  :hints (("Goal"
    :use ((:instance s14-B-fitted-fetch-is-its-own-selected-storage-word (env (s14-public-native-base rst rx prior)))
          (:instance s14-B-fitted-nonfetch-holds-its-retained-word (env (s14-public-native-base rst rx prior)))
          s14-B-hold-input-is-the-actual-prior-register
          s14-rotary-b-next-value-is-the-actual-rising-register)
    :in-theory (union-theories '(s14-B-fitted-clock-miter s14-B-fitted-clock-guard
      s14-arithmetic-and s14-arithmetic-eval-case-equal s14-arithmetic-eval-known-word
      s14-arithmetic-eval-case-select s14-rotary-controlled-and-evaluation
      s14-public-bit-difference-means-unequal svex-eval-of-quoted bitp
      (:e svex-kind) (:e svex-quote->val) (:e endp) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-B-stays-known-through-selected-fetches
  (implies (and (integerp (s14-fitted-b-prior prior))
                (s14-B-selected-fetch-history-p prior reset-rx))
    (integerp (s14-fitted-b-prior (s14-B-history-actual-state prior reset-rx))))
  :hints (("Goal" :induct (s14-B-selected-fetch-history-p prior reset-rx)
    :in-theory (union-theories '(s14-B-selected-fetch-history-p s14-B-history-actual-state
           s14-B-known-word-through-the-real-edge (:induction s14-B-selected-fetch-history-p))
       (theory 'minimal-theory))))))

(local (defthmd s14-B-cold-key-is-integer
  (implies (and (svar-p key) (member-equal key keys))
    (integerp (svex-env-lookup key (s14-native-cold-keys keys powerup))))
  :hints (("Goal" :induct (s14-native-cold-keys keys powerup)
    :in-theory (enable s14-native-cold-keys svex-env-lookup 4vec-fix 4vec-p)))))

(local (defthmd s14-B-width-projection-of-a-binary-word
  (implies (integerp word)
    (equal (4vec-concat 64 word 0) (loghead 64 word)))
  :hints (("Goal" :in-theory (e/d (4vec-concat 4vec 4vec->upper 4vec->lower
                                    2vec-p 2vec->val bitops::logapp-of-j-0)
                                (loghead))))))

(local (defthmd s14-B-known-in-cold-start
  (integerp (s14-fitted-b-prior (s14-native-cold powerup)))
  :hints (("Goal"
    :use ((:instance s14-B-cold-key-is-integer
             (key (s14-public-register-key (cadr *s14-fitted-b-operand-field*)))
             (keys (svex-alist-keys (car (s14-machine-tables))))))
    :in-theory (union-theories '(s14-fitted-b-prior s14-native-cold
       s14-B-width-projection-of-a-binary-word (:type-prescription acl2::loghead-type)
       (:e s14-public-register-key) (:e svar-p) (:e member-equal) (:e s14-machine-tables)
       (:e car) (:e cdr) (:e svex-alist-keys)) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-B-cold-and-selected-storage-fetches-establish-the-retained-word
  (implies (s14-B-selected-fetch-history-p (s14-native-cold powerup) reset-rx)
    (integerp (svex-eval (s14-arithmetic-source-word "b")
      (s14-public-native-base 1 issue-rx
        (s14-B-history-actual-state (s14-native-cold powerup) reset-rx)))))
  :hints (("Goal"
    :use (s14-B-known-in-cold-start
          (:instance s14-B-stays-known-through-selected-fetches (prior (s14-native-cold powerup)))
          (:instance s14-fit14-B-operand-from-the-actual-prior-register
            (rst 1) (rx issue-rx)
            (prior (s14-B-history-actual-state (s14-native-cold powerup) reset-rx))))
    :in-theory (theory 'minimal-theory) :do-not-induct t)))
