(in-package "SV")
(include-book "native-iterative-status-successor" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-model-readiness" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-registers" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; The #381 input term is the fitted word sampled on the request edge.
; The source operand binding for the age-two edge is tracked in #390.
(defund s14-divider-request-denominator-positive (env)
  (implies (equal (svex-eval (s14-divider-live-request-edge) env) 1)
    (posp (svex-eval (s14-fitted-divider-request-denominator) env))))

(defund s14-divider-status-fault-free-p (prior)
  (and (equal (svex-eval (s14-public-previous-term *s14-divider-zero-row*) prior) 0)
       (equal (svex-eval (s14-public-previous-term *s14-divider-fault-row*) prior) 0)))

(defund s14-iterative-controls-match-source-cursor-p (prior)
  (let ((cursor (m5d-vg-cursor-view prior)))
    (and (acl2::m5d-slow-model-cursor-status :div cursor
           (s14-fitted-slow-control-view nil prior))
         (acl2::m5d-slow-model-cursor-status :isqrt cursor
           (s14-fitted-slow-control-view t prior)))))

(local
 (defthmd s14-iterative-limit-evaluates-the-sliced-register
   (implies (natp width)
     (equal (svex-eval (s14-public-limit-term width term) env)
            (4vec-concat width (svex-eval term env) 0)))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval
     svex-apply svex-kind svex-quote->val)))))

(local
 (defthmd s14-iterative-variable-reads-its-environment
   (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
   :hints (("Goal" :in-theory (enable svex-eval)))))

(local
 (defthmd s14-iterative-real-register-word-ignores-input-overrides
   (implies (member-equal row (list *s14-divider-zero-row* *s14-divider-fault-row*))
     (equal (svex-eval (s14-public-previous-term row)
                      (s14-public-native-base rst rx prior))
            (svex-eval (s14-public-previous-term row) prior)))
   :hints (("Goal"
     :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field (field row)))
     :cases ((equal row *s14-divider-zero-row*))
     :in-theory (union-theories '(s14-public-previous-term s14-iterative-limit-evaluates-the-sliced-register
          s14-iterative-variable-reads-its-environment
          (:e s14-public-register-key) (:e svar-fix)
          (:e svex-env-boundp) (:e s14-machine-tables) member-equal (:e endp)
          (:e car) (:e cdr) (:e natp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-iterative-rising-word-is-the-sampled-successor-register
   (implies (and (bitp rst) (bitp rx) (natp (caddr row)))
      (equal (svex-eval (s14-public-risen-term row) (s14-public-native-base rst rx prior))
             (svex-eval (s14-public-previous-term row) (s14-public-native-high prior rst rx))))
   :hints (("Goal"
     :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr row))))
     :in-theory (union-theories '(s14-public-previous-term s14-public-risen-term
       s14-iterative-limit-evaluates-the-sliced-register s14-iterative-variable-reads-its-environment)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-iterative-evaluate-lower-comparison
   (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
     (equal (svex-eval (svex-call '< (list a b)) env)
            (if (< (svex-eval a env) (svex-eval b env)) -1 0)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-<
       2vec-p 2vec->val 4vec 4vec-p 4vec->upper 4vec->lower bool->vec)))))

(local
 (defund s14-positive-divider-request-test ()
   (s14-arithmetic-select (s14-divider-live-request-edge)
     (s14-arithmetic-case-equal (svex-call '< (list 0 (s14-fitted-divider-request-denominator))) -1)
     1)))

(local
 (defthmd s14-positive-divider-request-test-follows-native-domain
   (implies (and (bitp (svex-eval (s14-divider-live-request-edge) env))
                 (s14-divider-request-denominator-positive env))
      (equal (svex-eval (s14-positive-divider-request-test) env) 1))
   :hints (("Goal"
     :use ((:instance s14-arithmetic-eval-case-select
       (guard (s14-divider-live-request-edge))
       (set (s14-arithmetic-case-equal (svex-call '< (list 0 (s14-fitted-divider-request-denominator))) -1))
       (unset 1)))
     :in-theory (union-theories '(s14-divider-request-denominator-positive
       s14-positive-divider-request-test s14-arithmetic-eval-case-equal
       s14-iterative-evaluate-lower-comparison posp (:e equal) (:e bitp)
       (:e svex-call) (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted
       car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defund s14-iterative-fault-free-clock-guard ()
   (s14-arithmetic-and
    (list (s14-arithmetic-case-equal (s14-public-previous-term *s14-divider-zero-row*) 0)
          (s14-arithmetic-case-equal (s14-public-previous-term *s14-divider-fault-row*) 0)
          (s14-positive-divider-request-test)))))

(local
 (defund s14-iterative-next-fault-free-word ()
   (s14-arithmetic-and
    (list (s14-arithmetic-case-equal (s14-public-risen-term *s14-divider-zero-row*) 0)
          (s14-arithmetic-case-equal (s14-public-risen-term *s14-divider-fault-row*) 0)))))

(make-event
 (b* ((guard (s14-iterative-fault-free-clock-guard))
      (actual (s14-iterative-next-fault-free-word))
      (masks *s14-cursor-slow-control-input-masks*)
      (proof (s14-snapshot-checked-region-certificate
               (s14-slow-direct-error guard actual 1) masks)))
  (value
   `(local
     (defthmd s14-checked-positive-divider-clock-keeps-both-status-fields-clear
       (implies (and (s14-cursor-slow-control-inputs-known env)
                     (equal (svex-eval (s14-iterative-fault-free-clock-guard) env) 1))
         (equal (svex-eval (s14-iterative-next-fault-free-word) env) 1))
       :hints (("Goal"
         :use ((:instance s14-native-verified-live-clock-word-agreement
                  (guard ',guard) (actual ',actual) (expected 1)
                  (bools *s14-cursor-slow-control-input-masks*) (proof ',proof)))
         :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
           (:e s14-iterative-fault-free-clock-guard) (:e s14-iterative-next-fault-free-word)
           (:e s14-slow-direct-error) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
           svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
           (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))))

(local
 (defthmd s14-iterative-evaluate-arithmetic-conjunction
   (equal (svex-eval (svex-call 'bitand (list a b)) env)
          (4vec-bitand (svex-eval a env) (svex-eval b env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local
 (defthmd s14-physical-positive-request-establishes-the-fault-free-guard
   (let ((env (s14-public-native-base rst rx prior)))
     (implies (and (s14-cursor-slow-control-inputs-known env)
                   (s14-divider-request-denominator-positive env)
                   (s14-divider-status-fault-free-p prior))
       (equal (svex-eval (s14-iterative-fault-free-clock-guard) env) 1)))
   :hints (("Goal"
     :use ((:instance s14-fitted-divider-request-decode-is-binary (env (s14-public-native-base rst rx prior)))
           (:instance s14-positive-divider-request-test-follows-native-domain (env (s14-public-native-base rst rx prior)))
           (:instance s14-iterative-real-register-word-ignores-input-overrides
                      (row *s14-divider-zero-row*))
           (:instance s14-iterative-real-register-word-ignores-input-overrides
                      (row *s14-divider-fault-row*)))
     :in-theory (union-theories '(s14-iterative-fault-free-clock-guard
       s14-divider-status-fault-free-p s14-arithmetic-and s14-arithmetic-eval-case-equal
       s14-iterative-evaluate-arithmetic-conjunction (:e 4vec-bitand) (:e endp) (:e equal)
       (:e member-equal) (:e bitp)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-positive-fitted-divider-requests-preserve-zero-and-response-fault-low
  (let ((env (s14-public-native-base rst rx prior)))
    (implies (and (bitp rst) (bitp rx)
                  (s14-cursor-slow-control-inputs-known env)
                  (s14-divider-request-denominator-positive env)
                  (s14-divider-status-fault-free-p prior))
      (s14-divider-status-fault-free-p (s14-public-native-high prior rst rx))))
  :hints (("Goal"
    :use (s14-physical-positive-request-establishes-the-fault-free-guard
          (:instance s14-checked-positive-divider-clock-keeps-both-status-fields-clear
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-iterative-rising-word-is-the-sampled-successor-register (row *s14-divider-zero-row*))
          (:instance s14-iterative-rising-word-is-the-sampled-successor-register (row *s14-divider-fault-row*)))
    :in-theory (union-theories '(s14-iterative-next-fault-free-word
      s14-divider-status-fault-free-p s14-arithmetic-and s14-arithmetic-eval-case-equal
      s14-iterative-evaluate-arithmetic-conjunction (:e 4vec-bitand) (:e bitp) (:e endp) (:e equal) (:e natp)
      svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


(local
 (defconst *s14-divider-reset-status-fields*
   (list (cdr *s14-divider-zero-row*) (cdr *s14-divider-fault-row*))))

(local
 (defthmd s14-reset-minimum-clears-both-divider-status-bits
   (implies (bitp rx)
     (equal (s14-select-native-state *s14-divider-reset-status-fields* (s14-reset-state-minimum rx))
            '(0 0)))
   :hints (("Goal"
     :in-theory (union-theories '(bitp (:e s14-select-native-state) (:e s14-reset-state-minimum))
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-iterative-reset-state-samples-the-same-one-bit-registers
   (implies (equal (s14-select-native-state *s14-divider-reset-status-fields* env) '(0 0))
     (s14-divider-status-fault-free-p env))
   :hints (("Goal"
     :in-theory (enable s14-select-native-state s14-native-state-slice
       s14-divider-status-fault-free-p s14-public-previous-term s14-public-limit-term
       svex-eval svexlist-eval svex-apply
       4vec-part-select 4vec-concat 4vec-zero-ext 4vec-rsh 4vec-shift-core
       2vec-p 2vec->val 2vec)
     :do-not-induct t))))

(defthmd s14-physical-reset-starts-the-divider-with-no-zero-flag-or-response-fault
  (implies (bitp rx)
    (s14-divider-status-fault-free-p (s14-public-native-high prior 0 rx)))
  :hints (("Goal"
    :use ((:instance s14-qualified-reset-state-is-above-computed-minimum (old prior))
          s14-reset-minimum-clears-both-divider-status-bits
          (:instance s14-known-native-state-vector-survives-refinement
            (fields *s14-divider-reset-status-fields*) (lower (s14-reset-state-minimum rx))
            (actual (s14-reset-state-actual prior rx)))
          (:instance s14-iterative-reset-state-samples-the-same-one-bit-registers
            (env (s14-reset-state-actual prior rx))))
    :in-theory (union-theories '(s14-reset-state-actual s14-public-native-high (:e integer-listp))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-iterative-operation-is-the-proved-hardware-code
   (and (implies (equal op :div) (equal (s14-op-code op *s14-operation-order*) 9))
        (implies (equal op :isqrt) (equal (s14-op-code op *s14-operation-order*) 11)))
   :hints (("Goal" :in-theory (enable s14-op-code)))))

(local
 (defthmd s14-iterative-cursor-condition-cases-its-comparison
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term
       svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-iterative-healthy-implication-follows-binary-guard
   (implies (bitp (svex-eval a env))
     (equal (svex-eval (m5d-vg-imp a b) env)
            (if (equal (svex-eval a env) 1) (svex-eval b env) 1)))
   :hints (("Goal" :in-theory (enable m5d-vg-imp svex-eval svexlist-eval
                           svex-apply 4vec-? 3vec-? bitp)))))

(local
 (defun s14-iterative-health-all-evaluations (terms env)
   (if (endp terms) 1
     (4vec-bitand (svex-eval (car terms) env)
                  (s14-iterative-health-all-evaluations (cdr terms) env)))))

(local
 (defthmd s14-evaluate-iterative-healthy-conjunction
   (equal (svex-eval (m5d-vg-all terms) env) (s14-iterative-health-all-evaluations terms env))
   :hints (("Goal" :induct (len terms)
     :in-theory (e/d (s14-iterative-health-all-evaluations m5d-vg-all svex-eval svexlist-eval
                      svex-apply svex-kind svex-quote->val)
                     (4vec-bitand))))))

(defthmd s14-reached-divider-and-root-supply-the-fitted-health-contacts
  (let* ((view (m5d-vg-cursor-view prior))
         (op (acl2::m5d-clock-source-op (nth 2 view) (nth 7 view) (nth 8 view)))
         (age (nth 3 view))
         (env (s14-public-native-base 1 rx prior))
         (rootp (equal op :isqrt))
         (busy (svex-eval (m5d-vg-status-bit (if rootp "busy_q_0" "busy_q")) env))
         (valid (svex-eval (m5d-vg-status-bit (if rootp "root_valid" "div_valid")) env)))
    (implies (and (equal (car view) 1)
                  (acl2::m5d-hardware-coordinate-p (nth 2 view) (nth 7 view) (nth 8 view) (nth 9 view))
                  (member-equal op '(:div :isqrt))
                  (s14-iterative-controls-match-source-cursor-p prior)
                  (s14-divider-status-fault-free-p prior))
      (and (implies (equal age 2) (and (equal busy 0) (equal valid 0)))
           (implies (equal age 127)
             (and (equal valid 1)
                  (implies (equal op :div) (equal (svex-eval (m5d-vg-status-bit "div_fault") env) 0))))
           (m5d-vg-healthy-contacts prior rx))))
  :hints (("Goal"
    :cases ((equal (acl2::m5d-clock-source-op (nth 2 (m5d-vg-cursor-view prior))
                      (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))) :div)
            (equal (nth 3 (m5d-vg-cursor-view prior)) 2)
            (equal (nth 3 (m5d-vg-cursor-view prior)) 127))
    :use ((:instance s14-actual-active-op-decode-selects-the-original-m1-source-operation (rst 1))
          (:instance s14-current-busy-fault-and-age-terms-read-the-delay-registers (rst 1))
          (:instance s14-original-iterative-status-supplies-both-real-ready-and-valid-contacts (rootp nil) (rst 1))
          (:instance s14-original-iterative-status-supplies-both-real-ready-and-valid-contacts (rootp t) (rst 1))
          (:instance s14-iterative-operation-is-the-proved-hardware-code
            (op (acl2::m5d-clock-source-op (nth 2 (m5d-vg-cursor-view prior))
                  (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior)))))
          (:instance s14-iterative-real-register-word-ignores-input-overrides
                     (row *s14-divider-fault-row*) (rst 1)))
    :in-theory (union-theories '(s14-iterative-controls-match-source-cursor-p
       s14-divider-status-fault-free-p m5d-vg-healthy-contacts m5d-vg-arithmetic-healthy
       s14-iterative-cursor-condition-cases-its-comparison
       s14-evaluate-iterative-healthy-conjunction s14-iterative-health-all-evaluations
       s14-iterative-healthy-implication-follows-binary-guard
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
       (:e m5d-vg-prior-terms) (:e m5d-vg-status-bit) (:e s14-public-previous-term)
       (:e nth) (:e car) (:e cdr) (:e member-equal) member-equal (:e 4vec-bitand)
       (:e bitp) (:e booleanp) (:e endp) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-iterative-positive-request-is-defined
   (implies (s14-divider-request-denominator-positive env)
     (s14-divider-request-denominator-known env))
   :hints (("Goal" :in-theory (union-theories '(s14-divider-request-denominator-positive
                     s14-divider-request-denominator-known posp) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-iterative-uncancelled-is-the-real-public-permit
   (equal (m5d-vg-uncancelled prior rx)
          (equal (s14-public-real-permit prior 1 rx) 1))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-uncancelled s14-public-real-permit
       s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
       acl2::mv-nth (:e acl2::mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-iterative-progress-domain-supplies-source-coordinates
   (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
     (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
          (acl2::m5d-hardware-coordinate-p pc ell pos limit)))
   :hints (("Goal"
     :use (m5d-running-hardware-has-the-source-coordinate)
     :in-theory (union-theories '(acl2::m5d-live-coordinate-p)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-running-fitted-iterative-invariant-follows-the-next-actual-source-cursor
  (let* ((view (list 1 0 pc age i j k ell pos limit))
         (op (acl2::m5d-clock-source-op pc ell pos))
         (env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx)
                  (equal (m5d-vg-cursor-view prior) view)
                  (s14-progress-domain view)
                  (m5d-vg-known-words env)
                  (m5d-vg-uncancelled prior rx)
                  (implies (not (member-equal op '(:div :isqrt)))
                    (m5d-vg-healthy-contacts prior rx))
                  (s14-cursor-slow-control-inputs-known env)
                  (s14-iterative-controls-match-source-cursor-p prior)
                  (s14-divider-status-fault-free-p prior)
                  (s14-divider-request-denominator-positive env))
      (and (equal (m5d-vg-cursor-view next) (acl2::m5d-pc-target pc age i j k ell pos limit))
           (s14-iterative-controls-match-source-cursor-p next)
           (s14-divider-status-fault-free-p next)
           (s14-iterative-registers-known next)
           (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next))))
  :hints (("Goal"
    :use (s14-iterative-progress-domain-supplies-source-coordinates
          m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
          s14-reached-divider-and-root-supply-the-fitted-health-contacts
          s14-iterative-uncancelled-is-the-real-public-permit
          (:instance s14-running-real-iterative-clock-preserves-the-original-next-age-model (rootp nil))
          (:instance s14-running-real-iterative-clock-preserves-the-original-next-age-model (rootp t))
          (:instance s14-positive-fitted-divider-requests-preserve-zero-and-response-fault-low (rst 1))
          (:instance s14-fitted-iterative-status-mask-preserved-at-the-real-edge (rst 1))
          (:instance s14-iterative-positive-request-is-defined (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-iterative-controls-match-source-cursor-p
      nth (:e zp) (:e binary-+) (:e bitp) (:e booleanp)
      (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-iterative-both-engines-idle-p (prior)
  (let ((div (s14-fitted-slow-control-view nil prior))
        (root (s14-fitted-slow-control-view t prior)))
    (and (equal (nth 0 div) 0) (equal (nth 1 div) 0)
         (equal (nth 0 root) 0) (equal (nth 1 root) 0)
         (unsigned-byte-p 6 (nth 2 div)) (unsigned-byte-p 5 (nth 2 root)))))

(local
 (defthmd s14-iterative-age-zero-or-parked-model-is-idle
    (let ((view (m5d-vg-cursor-view prior)))
      (implies (and (or (not (equal (nth 0 view) 1)) (equal (nth 3 view) 0))
                    (s14-iterative-controls-match-source-cursor-p prior))
        (s14-iterative-both-engines-idle-p prior)))
    :hints (("Goal"
      :in-theory (union-theories '(s14-iterative-controls-match-source-cursor-p
        s14-iterative-both-engines-idle-p acl2::m5d-slow-model-cursor-status
        acl2::m5d-slow-engine-selected acl2::m5d-slow-age-status (:e <) (:e equal))
        (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-iterative-source-operations-have-128-clocks
   (implies (member-equal (acl2::m5d-clock-source-op pc ell pos) '(:div :isqrt))
     (equal (acl2::m5d-pc-slot pc ell pos) 128))
   :hints (("Goal" :in-theory (e/d (acl2::m5d-clock-source-op acl2::m5d-pc-slot acl2::tp-slot)
     (acl2::m5d-source-block acl2::m5d-body-width acl2::m5d-within-block acl2::m5d-first-pc
      acl2::m5d-next-block-site acl2::m5d-pc-dim acl2::tp-count acl2::tp-layer (tau-system)))))))

(local
 (defthmd s14-age-127-advances-to-age-zero-for-every-128-clock-slot
   (implies (equal (acl2::m5d-pc-slot pc ell pos) 128)
     (equal (nth 3 (acl2::m5d-pc-target pc 127 i j k ell pos limit)) 0))
   :hints (("Goal" :in-theory (e/d (acl2::m5d-pc-target acl2::m5d-pc-class)
     (acl2::m5d-pc-slot acl2::m5d-within-block acl2::m5d-body-width acl2::m5d-pc-dim
      acl2::m5d-first-pc acl2::m5d-next-block-site))
     :do-not-induct t))))

(defthmd s14-iterative-retirement-leaves-both-engines-idle-even-before-another-slow-slot
  (let* ((view (list 1 0 pc 127 i j k ell pos limit))
         (env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx) (member-equal (acl2::m5d-clock-source-op pc ell pos) '(:div :isqrt))
                  (equal (m5d-vg-cursor-view prior) view)
                  (s14-progress-domain view)
                  (m5d-vg-known-words env) (m5d-vg-uncancelled prior rx)
                  (m5d-vg-healthy-contacts prior rx)
                  (s14-cursor-slow-control-inputs-known env)
                  (s14-iterative-controls-match-source-cursor-p prior)
                  (s14-divider-status-fault-free-p prior)
                  (s14-divider-request-denominator-positive env))
      (and (equal (nth 3 (m5d-vg-cursor-view next)) 0)
           (s14-iterative-both-engines-idle-p next)
           (s14-divider-status-fault-free-p next))))
  :hints (("Goal"
    :use ((:instance s14-running-fitted-iterative-invariant-follows-the-next-actual-source-cursor (age 127))
          s14-iterative-source-operations-have-128-clocks
          s14-age-127-advances-to-age-zero-for-every-128-clock-slot
          (:instance s14-iterative-age-zero-or-parked-model-is-idle
             (prior (s14-public-native-high prior 1 rx))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))


(local
 (defthmd s14-iterative-zero-permit-contact-is-the-native-preedge-value
   (and (equal (svex-eval (m5d-vg-contact "chip/service/n216_7")
                           (s14-public-native-base 1 rx prior))
               (s14-public-real-permit prior 1 rx))
        (equal (svex-eval (s14-public-pre-contact "chip/service/n216_7")
                           (s14-public-native-base 1 rx prior))
               (s14-public-real-permit prior 1 rx)))
   :hints (("Goal"
     :use ((:instance m5d-vg-probe-is-the-real-low-half-clock-contact
                 (name "chip/service/n216_7") (rst 1))
           (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
                 (wire "chip/service/n216_7") (rst 1)))
     :in-theory (union-theories '(s14-public-real-permit s14-public-native-pre
       s14-native-observed-rise s14-half-clock-has-pair-shape
       acl2::mv-nth (:e acl2::mv-nth) (:e zp) (:e binary-+)
       (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-iterative-known-zero-annuls-the-qualifying-conjunction
   (and (equal (4vec-bitand 0 x) 0)
        (equal (4vec-bitand x 0) 0))
   :hints (("Goal" :in-theory (enable 4vec-bitand 3vec-bitand
                               4vec 4vec->upper 4vec->lower 3vec-fix)))))

(local
 (defthmd s14-iterative-disabled-or-parked-clock-takes-no-divider-input
   (let ((env (s14-public-native-base 1 rx prior)))
     (implies (or (equal (s14-public-real-permit prior 1 rx) 0)
                  (equal (car (m5d-vg-cursor-view prior)) 0))
       (equal (svex-eval (s14-divider-live-request-edge) env) 0)))
   :hints (("Goal"
     :use (s14-iterative-zero-permit-contact-is-the-native-preedge-value
           (:instance s14-current-busy-fault-and-age-terms-read-the-delay-registers (rst 1)))
     :in-theory (union-theories '(s14-divider-live-request-edge
       s14-evaluate-iterative-healthy-conjunction s14-iterative-health-all-evaluations
       s14-iterative-known-zero-annuls-the-qualifying-conjunction
       s14-iterative-cursor-condition-cases-its-comparison
       (:e m5d-vg-prior-terms) (:e s14-slow-projected-control-rows)
       (:e car) (:e cdr) (:e nth) (:e endp) (:e equal)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defconst *s14-iterative-cancelled-field-rows*
   (list (car (s14-slow-projected-control-rows nil :busy))
         (car (s14-slow-projected-control-rows nil :valid))
         (car (s14-slow-projected-control-rows nil :iteration))
         (car (s14-slow-projected-control-rows t :busy))
         (car (s14-slow-projected-control-rows t :valid))
         (car (s14-slow-projected-control-rows t :iteration))
         *s14-divider-zero-row* *s14-divider-fault-row*)))

(local
 (defconst *s14-iterative-cancelled-zero-record*
   (pairlis$ *s14-iterative-cancelled-field-rows*
             (repeat (len *s14-iterative-cancelled-field-rows*) 0))))

(local
 (defund s14-iterative-cancel-tested-edge ()
   (s14-arithmetic-register-difference *s14-iterative-cancelled-zero-record*)))

(make-event
 (b* ((guard (s14-arithmetic-case-equal (s14-public-pre-contact "chip/service/n216_7") 0))
      (actual (s14-iterative-cancel-tested-edge))
      (masks *s14-cursor-slow-control-input-masks*)
      (proof (s14-snapshot-checked-region-certificate
               (s14-slow-direct-error guard actual 0) masks)))
  (value
   `(local
     (defthmd s14-checked-cancel-clears-every-iterative-control-row
       (implies (and (s14-cursor-slow-control-inputs-known env)
                     (equal (svex-eval (s14-public-pre-contact "chip/service/n216_7") env) 0))
         (equal (svex-eval (s14-iterative-cancel-tested-edge) env) 0))
       :hints (("Goal"
         :use ((:instance s14-native-verified-live-clock-word-agreement
                  (guard ',guard) (actual ',actual) (expected 0)
                  (bools *s14-cursor-slow-control-input-masks*) (proof ',proof))
                 (:instance s14-arithmetic-eval-case-equal
                   (a (s14-public-pre-contact "chip/service/n216_7")) (b 0)))
         :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
           s14-arithmetic-eval-case-equal (:e s14-public-pre-contact)
           (:e s14-arithmetic-case-equal) (:e s14-iterative-cancel-tested-edge)
           (:e s14-slow-direct-error) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
           svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal))
           (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))))

(local
 (defthmd s14-iterative-cancel-types-every-selected-next-row
   (implies (and (bitp rst) (bitp rx) (natp (caddr row))
                 (assoc-equal row *s14-iterative-cancelled-zero-record*)
                 (equal (cdr (assoc-equal row *s14-iterative-cancelled-zero-record*)) 0)
                 (equal (svex-eval (s14-iterative-cancel-tested-edge)
                                   (s14-public-native-base rst rx prior)) 0))
     (equal (svex-eval (s14-public-previous-term row) (s14-public-native-high prior rst rx)) 0))
   :hints (("Goal"
     :use (s14-iterative-rising-word-is-the-sampled-successor-register
           (:instance s14-arithmetic-no-difference-names-every-physical-field
             (field row) (fields *s14-iterative-cancelled-zero-record*)
             (env (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-iterative-cancel-tested-edge (:e cdr) (:e equal)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-actual-clear-permit-cancels-the-two-engines-and-clears-their-masks
  (let* ((env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx) (s14-cursor-slow-control-inputs-known env)
                  (equal (s14-public-real-permit prior 1 rx) 0))
      (and (equal (s14-fitted-slow-control-view nil next) '(0 0 0))
           (equal (s14-fitted-slow-control-view t next) '(0 0 0))
           (s14-divider-status-fault-free-p next)
           (s14-iterative-registers-known next)
           (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next))))
  :hints (("Goal"
    :use (s14-iterative-zero-permit-contact-is-the-native-preedge-value
          s14-iterative-disabled-or-parked-clock-takes-no-divider-input
          (:instance s14-checked-cancel-clears-every-iterative-control-row
                     (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fitted-iterative-status-mask-preserved-at-the-real-edge (rst 1)))
    :in-theory (union-theories '(s14-divider-request-denominator-known
       s14-iterative-cancel-types-every-selected-next-row
       s14-fitted-slow-control-view s14-divider-status-fault-free-p
       (:e s14-slow-projected-control-rows) (:e assoc-equal) (:e natp) (:e equal) (:e bitp)
       (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; The core clock proof supplies the fitted post-edge cursor. A released
; parked clock can remain parked or enter the age-zero source slot.
(defthmd s14-released-park-keeps-both-idle-engines-ready-for-the-next-entry
  (let* ((view (m5d-vg-cursor-view prior))
         (env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx))
         (after (m5d-vg-cursor-view next)))
    (implies (and (bitp rx) (equal (car view) 0) (equal (nth 1 view) 0)
                  (unsigned-byte-p 7 (nth 3 view))
                  (equal (s14-public-real-permit prior 1 rx) 1)
                  (s14-cursor-slow-control-inputs-known env)
                  (s14-iterative-controls-match-source-cursor-p prior)
                  (s14-divider-status-fault-free-p prior)
                  (or (equal (car after) 0) (equal (nth 3 after) 0)))
      (and (s14-iterative-controls-match-source-cursor-p next)
           (s14-iterative-both-engines-idle-p next)
           (s14-divider-status-fault-free-p next)
           (s14-iterative-registers-known next))))
  :hints (("Goal"
    :use (s14-iterative-disabled-or-parked-clock-takes-no-divider-input
          (:instance s14-each-qualified-real-edge-follows-the-old-or-restarted-iterative-deadline
                     (rootp nil) (rst 1))
          (:instance s14-each-qualified-real-edge-follows-the-old-or-restarted-iterative-deadline
                     (rootp t) (rst 1))
          (:instance s14-positive-fitted-divider-requests-preserve-zero-and-response-fault-low (rst 1))
          (:instance s14-fitted-iterative-status-mask-preserved-at-the-real-edge (rst 1)))
    :in-theory (union-theories '(s14-iterative-controls-match-source-cursor-p
       s14-iterative-both-engines-idle-p s14-divider-request-denominator-positive
       s14-divider-request-denominator-known acl2::m5d-slow-model-cursor-status
       acl2::m5d-slow-engine-selected acl2::m5d-slow-age-clock acl2::m5d-slow-age-status
       nth (:e zp) (:e binary-+) car-cons cdr-cons (:e bitp) (:e booleanp) (:e equal) (:e <))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


(defthmd s14-iterative-entry-starts-at-the-idle-source-age-model
  (let ((cursor (m5d-vg-cursor-view prior)))
    (implies (and (or (not (equal (nth 0 cursor) 1)) (equal (nth 3 cursor) 0))
                  (equal (s14-fitted-slow-control-view nil prior) '(0 0 0))
                  (equal (s14-fitted-slow-control-view t prior) '(0 0 0)))
      (s14-iterative-controls-match-source-cursor-p prior)))
  :hints (("Goal"
    :use ((:instance acl2::m5d-slow-status-is-idle-on-any-entry-cursor
                     (acl2::cursor (m5d-vg-cursor-view prior)) (acl2::engine :div))
          (:instance acl2::m5d-slow-status-is-idle-on-any-entry-cursor
                     (acl2::cursor (m5d-vg-cursor-view prior)) (acl2::engine :isqrt)))
    :in-theory (union-theories '(s14-iterative-controls-match-source-cursor-p)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-compulsory-reset-establishes-the-iterative-readiness-state
  (let ((next (s14-public-native-high (s14-native-cold powerup) 0 rx)))
    (implies (bitp rx)
      (and (s14-iterative-registers-known next)
           (s14-divider-status-fault-free-p next)
           (equal (s14-fitted-slow-control-view nil next) '(0 0 0))
           (equal (s14-fitted-slow-control-view t next) '(0 0 0))
           (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next))))
  :hints (("Goal"
    :use ((:instance s14-iterative-status-and-counters-are-binary-from-every-physical-reset
                     (prior (s14-native-cold powerup)))
          (:instance s14-physical-reset-starts-the-divider-with-no-zero-flag-or-response-fault
                     (prior (s14-native-cold powerup))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
