(in-package "SV")

(include-book "source-cached-step-operand-sampling" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

; Reconstruct the observer's ordered list of address-value pairs.

(defun s260-observed-argument-index-induct (index roles words)
  (if (or (zp index) (endp roles))
      words
    (s260-observed-argument-index-induct (1- index) (cdr roles) (cdr words))))

(defthmd s260-direct-observed-argument-decodes-the-corresponding-word
  (implies (and (natp index) (< index (len roles)) (< index (len words)))
           (equal (cadr (nth index (s260-observed-args roles prior words extra pre)))
                  (s260-pin-word (nth index words) 64 t)))
  :hints (("Goal" :induct (s260-observed-argument-index-induct index roles words)
           :in-theory (e/d (s260-observed-args) (s260-pin-word)))))

(defthmd s260-issue-arity-is-natural
  (natp (s260-operation-arity op))
  :hints (("Goal" :in-theory (enable s260-operation-arity))))

(defthmd s260-an-operand-in-the-direct-portion-is-decoded-from-its-bus
  (b* ((roles (cadr (nth pc *s260-mux-roles*)))
       (words (s260-port-values (s260-operand-outputs) pre))
       (arity (s260-operation-arity op)))
    (implies (and (natp index) (< index arity) (< index (len roles)))
             (equal (cadr (nth index (s260-sampled-issue-args pc op pre ghost)))
                    (s260-pin-word (nth index words) 64 t))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-direct-observed-argument-decodes-the-corresponding-word
                   (roles (cadr (nth pc *s260-mux-roles*))) (prior (cadr ghost)) (extra op)
                   (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) pre)))))
           :in-theory (union-theories '(s260-sampled-issue-args s260-issue-arity-is-natural
                         acl2::len-of-take acl2::nth-of-take acl2::nfix-when-natp)
                                      (theory 'minimal-theory)))))

(defthmd s260-extra-observed-argument-comes-from-the-indexed-rom-response
  (implies (and (natp index) (< index (len roles)) (<= (len words) index))
           (equal (cadr (nth index (s260-observed-args roles prior words extra pre)))
                  (case extra
                    (:embed (s260-pin-word (s260-core-pin "weight_q" pre) 10 t))
                    (:lut (s260-pin-word (s260-core-pin "exp_value" pre) 31 nil))
                    (otherwise :unobserved))))
  :hints (("Goal" :induct (s260-observed-argument-index-induct index roles words)
           :in-theory (e/d (s260-observed-args) (s260-pin-word)))))

(defthmd s260-an-indexed-rom-operand-is-decoded-from-the-response
  (b* ((roles (cadr (nth pc *s260-mux-roles*)))
       (arity (s260-operation-arity op)))
    (implies (and (natp index) (<= arity index) (< index (len roles)))
             (equal (cadr (nth index (s260-sampled-issue-args pc op pre ghost)))
                    (case op
                      (:embed (s260-pin-word (s260-core-pin "weight_q" pre) 10 t))
                      (:lut (s260-pin-word (s260-core-pin "exp_value" pre) 31 nil))
                      (otherwise :unobserved)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-extra-observed-argument-comes-from-the-indexed-rom-response
                   (roles (cadr (nth pc *s260-mux-roles*))) (prior (cadr ghost)) (extra op)
                   (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) pre)))))
           :in-theory (union-theories '(s260-sampled-issue-args s260-issue-arity-is-natural
                         acl2::len-of-take acl2::nth-of-take acl2::nfix-when-natp)
                                      (theory 'minimal-theory)))))

(defund s260-issue-argument-count-at-program-site-p (pc)
  (let* ((op (car (s260-address-instruction pc)))
         (roles (cadr (nth pc *s260-mux-roles*))))
    (equal (len roles)
           (+ (s260-operation-arity op) (if (member-eq op '(:embed :lut)) 1 0)))))

(defun s260-issue-argument-counts-checked (n)
  (if (zp n) t
    (and (s260-issue-argument-count-at-program-site-p (1- n))
         (s260-issue-argument-counts-checked (1- n)))))

(defthmd s260-each-bounded-site-has-the-checked-argument-count
  (implies (and (natp pc) (< pc (nfix n)) (s260-issue-argument-counts-checked n))
           (s260-issue-argument-count-at-program-site-p pc))
  :hints (("Goal" :induct (s260-issue-argument-counts-checked n)
           :in-theory (disable s260-issue-argument-count-at-program-site-p))))

(defthmd s260-observer-arity-includes-just-one-extra-word-for-indexed-rom
  (implies (and (natp pc) (< pc 104) (equal op (car (s260-address-instruction pc))))
           (equal (len (cadr (nth pc *s260-mux-roles*)))
                  (+ (s260-operation-arity op) (if (member-eq op '(:embed :lut)) 1 0))))
  :hints (("Goal" :use ((:instance s260-each-bounded-site-has-the-checked-argument-count (n 104)))
           :in-theory (union-theories '(s260-issue-argument-count-at-program-site-p
                                        (:e s260-issue-argument-counts-checked) (:e nfix))
                                      (theory 'minimal-theory)))))

(defthmd s260-each-role-contributes-one-observed-argument
  (equal (len (s260-observed-args roles prior words op pre)) (len roles))
  :hints (("Goal" :induct (s260-observed-args roles prior words op pre)
           :in-theory (union-theories '(s260-observed-args len endp atom car-cons cdr-cons
                                        (:e consp) (:e len) (:e binary-+))
                                      (theory 'minimal-theory)))))

(defun s260-two-field-arguments-p (args)
  (if (atom args)
      (null args)
    (and (consp (car args)) (consp (cdar args)) (null (cddar args))
         (s260-two-field-arguments-p (cdr args)))))

(defun s260-issue-argument-values (args)
  (if (atom args)
      nil
    (cons (cadar args) (s260-issue-argument-values (cdr args)))))

(defthmd s260-observed-arguments-are-address-value-pairs
  (s260-two-field-arguments-p (s260-observed-args roles prior words op pre))
  :hints (("Goal" :induct (s260-observed-args roles prior words op pre)
           :in-theory (union-theories '(s260-observed-args s260-two-field-arguments-p
                                        endp atom car-cons cdr-cons (:e consp) (:e not))
                                      (theory 'minimal-theory)))))

(defthmd s260-ordinary-reference-arguments-are-address-value-pairs
  (s260-two-field-arguments-p (acl2::tp-args operands env ram rom tape))
  :hints (("Goal" :induct (acl2::tp-args operands env ram rom tape)
           :in-theory (union-theories '(acl2::tp-args s260-two-field-arguments-p
                                        endp atom car-cons cdr-cons (:e consp) (:e not))
                                      (theory 'minimal-theory)))))

(defthmd s260-two-field-arguments-preserved-by-appending-one-pair
  (implies (s260-two-field-arguments-p args)
           (s260-two-field-arguments-p (append args (list (list address word)))))
  :hints (("Goal" :induct (len args)
           :in-theory (union-theories '(s260-two-field-arguments-p binary-append
                                        len endp atom car-cons cdr-cons (:e consp) (:e not))
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-transaction-uses-address-value-pairs
  (s260-two-field-arguments-p (cadr (acl2::tp-transaction decoded ram rom tape)))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(acl2::tp-transaction
                         s260-two-field-arguments-preserved-by-appending-one-pair
                         s260-ordinary-reference-arguments-are-address-value-pairs
                         car-cons cdr-cons (:e eql) (:e equal) (:e consp))
                                      (theory 'minimal-theory)))))

(defun s260-argument-pair-list-induct (a b)
  (if (or (atom a) (atom b)) nil
    (s260-argument-pair-list-induct (cdr a) (cdr b))))

(defthm s260-exact-addresses-and-values-determine-the-complete-argument-list
  (implies (and (s260-two-field-arguments-p a) (s260-two-field-arguments-p b)
                (equal (strip-cars a) (strip-cars b))
                (equal (s260-issue-argument-values a) (s260-issue-argument-values b)))
           (equal a b))
  :hints (("Goal" :induct (s260-argument-pair-list-induct a b)
           :in-theory (enable s260-two-field-arguments-p s260-issue-argument-values
                              strip-cars)
           :do-not '(preprocess generalize)))
  :rule-classes nil)

; Match each observed operand value and combine the list with the verified issue signals.

(defthmd s260-stripping-argument-addresses-preserves-length
  (equal (len (strip-cars args)) (len args))
  :hints (("Goal" :induct (len args) :in-theory (enable strip-cars))))

(defthmd s260-the-last-reference-operand-is-at-its-final-index
  (implies (and (true-listp xs) (consp xs))
           (equal (nth (1- (len xs)) xs) (car (last xs))))
  :hints (("Goal" :induct (len xs) :in-theory (enable last nth))))

(defthmd s260-cached-issue-argument-count-matches-the-instruction-and-the-reference
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (pin (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-instrumented-rise before pin fixed)))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       (pc (nth 2 (s260-saved-cursor before fixed)))
       (tx (acl2::m5d-inflight rom s))
       (op (car tx))
       (obs (s260-sampled-issue-args pc op pre ghost))
       (roles (cadr (nth pc *s260-mux-roles*))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list pin)) origin rom running)
                  (equal (acl2::tp-get :age s) 2))
             (and (equal (len roles) (+ (s260-operation-arity op) (if (member-equal op '(:embed :lut)) 1 0)))
                  (equal (len obs) (len roles))
                  (equal (len (cadr tx)) (len roles)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-every-cached-issue-clock-has-one-matched-operation-with-the-exact-addresses
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-aligned-transaction-has-the-current-source-operation
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom
                       (s260-trained-tensors)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-progress-domain-at-an-aligned-source-clock
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom
                       (s260-trained-tensors)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor
                     (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                     (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))
                 (:instance s260-stripping-argument-addresses-preserves-length
                   (args (s260-sampled-issue-args (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (s260-source-configuration))) (car (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running))) (mv-nth 1
                       (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (list 1 finish-rx) (s260-source-configuration))) (s260-observer-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration) origin launch-ghost))))
                 (:instance s260-stripping-argument-addresses-preserves-length
                   (args (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running)))))
                 (:instance s260-observer-arity-includes-just-one-extra-word-for-indexed-rom
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (s260-source-configuration)))) (op (car (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
           :in-theory (union-theories '(s260-stripping-argument-addresses-preserves-length
                         s260-each-role-contributes-one-observed-argument s260-sampled-issue-args)
                                      (theory 'minimal-theory)))))

(defthmd s260-two-field-arguments-p-implies-true-list
  (implies (s260-two-field-arguments-p args) (true-listp args))
  :hints (("Goal" :induct (s260-two-field-arguments-p args)
           :in-theory (enable s260-two-field-arguments-p))))

(defthmd s260-an-aligned-reference-transaction-is-a-list-of-argument-pairs
  (implies (s260-core-matches-running-model before fixed s rom)
           (and (s260-two-field-arguments-p (cadr (acl2::m5d-inflight rom s)))
                (true-listp (cadr (acl2::m5d-inflight rom s)))))
  :hints (("Goal" :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                         (prior before) (rx 0)))
           :in-theory (union-theories '(s260-site-transaction-for-cursor
                         s260-model-transaction-at-source-site
                         s260-reference-transaction-uses-address-value-pairs
                         s260-two-field-arguments-p-implies-true-list
                         (:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-the-cached-issue-samples-the-indexed-rom-response
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (pin (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-instrumented-rise before pin fixed)))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list pin)) origin rom running)
                  (equal (acl2::tp-get :age s) 2)
                  (member-equal (car tx) '(:embed :lut)))
             (equal (s260-indexed-issue-word (car tx) pre) (cadar (last (cadr tx))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-age-two-clock-follows-the-two-live-fetch-pins
                 (:instance s260-cached-issue-samples-the-indexed-rom-response-after-its-two-fetches
                   (prefix (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (fetch-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))
                   (wait-rx (cadr (car (last segment)))) (issue-rx finish-rx)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-each-cached-observed-issue-operand-value-matches
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (pin (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-instrumented-rise before pin fixed)))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       (pc (nth 2 (s260-saved-cursor before fixed)))
       (tx (acl2::m5d-inflight rom s))
       (args (s260-sampled-issue-args pc (car tx) pre ghost)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list pin)) origin rom running)
                  (equal (acl2::tp-get :age s) 2)
                  (natp index) (< index (len args)))
             (equal (cadr (nth index args)) (cadr (nth index (cadr tx))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cached-issue-argument-count-matches-the-instruction-and-the-reference
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-an-aligned-reference-transaction-is-a-list-of-argument-pairs
                   (before (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom
                       (s260-trained-tensors)))
                 (:instance s260-the-last-reference-operand-is-at-its-final-index (xs (cadr (acl2::m5d-inflight
                     (s260-trained-tensors) (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                 (:instance s260-the-cached-issue-samples-the-indexed-rom-response (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-each-real-direct-bus-samples-the-exact-cached-reference-argument (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-an-operand-in-the-direct-portion-is-decoded-from-its-bus
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (s260-source-configuration)))) (op (car (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)))) (pre (mv-nth 1
                       (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (list 1 finish-rx) (s260-source-configuration)))) (ghost (s260-observer-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration) origin launch-ghost)))
                 (:instance s260-an-indexed-rom-operand-is-decoded-from-the-response
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (s260-source-configuration)))) (op (car (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)))) (pre (mv-nth 1
                       (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (list 1 finish-rx) (s260-source-configuration)))) (ghost (s260-observer-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration) origin launch-ghost))))
           :in-theory (union-theories '(s260-indexed-issue-word natp member-equal endp atom
                                        (:e len) (:e last) (:e s260-operation-arity) (:type-prescription len)
                                        (:e binary-+) (:e unary--) (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defun s260-differing-argument-value-index (a b)
  (if (or (atom a) (atom b) (not (equal (cadar a) (cadar b))))
      0
    (1+ (s260-differing-argument-value-index (cdr a) (cdr b)))))

(defthmd s260-unequal-argument-value-lists-have-a-differing-index
  (let ((i (s260-differing-argument-value-index a b)))
    (implies (and (equal (len a) (len b))
                  (not (equal (s260-issue-argument-values a) (s260-issue-argument-values b))))
             (and (natp i) (< i (len a))
                  (not (equal (cadr (nth i a)) (cadr (nth i b)))))))
  :hints (("Goal" :induct (s260-differing-argument-value-index a b)
           :in-theory (enable s260-issue-argument-values
                              s260-differing-argument-value-index nth))))

(defthmd s260-cached-observed-issue-arguments-equal-the-reference-arguments
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       ((mv & pre &) (s260-instrumented-rise before p fixed))
       (pc (nth 2 (s260-saved-cursor before fixed)))
       (tx (acl2::m5d-inflight rom s))
       (obs (s260-sampled-issue-args pc (car tx) pre ghost)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2))
             (equal obs (cadr tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cached-issue-argument-count-matches-the-instruction-and-the-reference
                 stories260k-rtl-every-cached-issue-clock-has-one-matched-operation-with-the-exact-addresses
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-an-aligned-reference-transaction-is-a-list-of-argument-pairs
                   (before (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom
                       (s260-trained-tensors)))
                 (:instance s260-observed-arguments-are-address-value-pairs
                   (roles (cadr (nth (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (s260-source-configuration))) *s260-mux-roles*)))
                   (prior (cadr (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration) origin launch-ghost))) (op (car
                       (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running)))) (pre (mv-nth 1 (s260-instrumented-rise
                       (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration)) (list 1 finish-rx)
                       (s260-source-configuration))))
                   (words (take (s260-operation-arity (car (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)))) (s260-port-values
                       (s260-operand-outputs) (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (list 1 finish-rx) (s260-source-configuration)))))))
                 (:instance s260-unequal-argument-value-lists-have-a-differing-index
                   (a (s260-sampled-issue-args (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (s260-source-configuration))) (car (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running))) (mv-nth 1
                       (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (list 1 finish-rx) (s260-source-configuration))) (s260-observer-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration) origin launch-ghost))) (b (cadr (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                 (:instance s260-each-cached-observed-issue-operand-value-matches
                   (index (s260-differing-argument-value-index (s260-sampled-issue-args (nth 2 (s260-saved-cursor
                       (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (car
                       (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running))) (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment
                       (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration)) (list 1 finish-rx) (s260-source-configuration)))
                       (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration) origin launch-ghost)) (cadr
                       (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running))))))
                 (:instance s260-exact-addresses-and-values-determine-the-complete-argument-list
                   (a (s260-sampled-issue-args (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (s260-source-configuration))) (car (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running))) (mv-nth 1
                       (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (list 1 finish-rx) (s260-source-configuration))) (s260-observer-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration) origin launch-ghost))) (b (cadr (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
           :in-theory (union-theories '(s260-sampled-issue-args) (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-issue-clock-satisfies-v2
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (edge (+ origin (len segment)))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2)
                  (equal (car ghost) (acl2::tp-get :owner s)))
             (acl2::tp-v2-matches (list p) (list record) edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cached-observed-issue-arguments-equal-the-reference-arguments
                 stories260k-rtl-every-cached-issue-clock-has-one-matched-operation-with-the-exact-addresses
                 (:instance s260-one-matching-quiet-tx-clock (p (list 1 finish-rx)) (pins nil) (rest nil)
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running))))
           :expand ((:free (i rom s) (acl2::tp-v2-matches nil nil i rom s)))
           :in-theory (union-theories '(endp atom true-listp (:e consp) (:e equal) (:e not) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
