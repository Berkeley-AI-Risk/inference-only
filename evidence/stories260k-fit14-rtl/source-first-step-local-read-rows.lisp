(in-package "SV")

(include-book "source-first-step-ordinary-read-rows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Each scalar fetch contact fans out to every bit plane of its register.

(defund s260-scalar-observer-fetch-paths (bank)
  (b* ((row (assoc-equal bank *s14-model-banks*))
       (operand (cadr (assoc-equal bank *s14-operand-ports*))))
    (s260-scalar-fetch-ports (nth 4 row) (concatenate 'string operand "_bit"))))

(defund s260-scalar-fetch-enable-path (bank)
  (cons "core" (nth 1 (s260-scalar-description bank))))

(defund s260-scalar-observer-fetch-fanout-checked-p (bank)
  (b* ((table (s260-instrumented-ports))
       (paths (s260-scalar-observer-fetch-paths bank))
       (enable (list (s260-scalar-fetch-enable-path bank))))
    (and (consp paths) (equal (len paths) (s260-scalar-width bank))
         (s260-projected-paths-known-p paths table)
         (s260-projected-paths-known-p enable table)
         (equal (s260-port-rhses paths table)
                (repeat (len paths) (car (s260-port-rhses enable table)))))))

(defthmd s260-all-nine-scalar-fetch-control-nets-fan-out-to-the-observer-planes
  (implies (s260-scalar-key-p bank)
           (s260-scalar-observer-fetch-fanout-checked-p bank))
  :hints (("Goal" :in-theory (union-theories '(s260-scalar-key-p member-equal
                         (:e s260-scalar-observer-fetch-fanout-checked-p) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-repeated-expressions-evaluate-to-repeated-words
  (equal (svexlist-eval (repeat n x) env)
         (repeat n (svex-eval x env)))
  :hints (("Goal" :induct (repeat n x)
           :in-theory (enable repeat svexlist-eval))))

(defthmd s260-scalar-observer-samples-the-uniform-fetch-enable
  (b* ((table (s260-instrumented-ports))
       (paths (s260-scalar-observer-fetch-paths bank))
       (enable (s260-scalar-fetch-enable-path bank))
       (sample (svex-alist-eval table env)))
    (implies (s260-scalar-key-p bank)
             (equal (s260-port-values paths sample)
                    (repeat (s260-scalar-width bank) (s260-pin enable sample)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-all-nine-scalar-fetch-control-nets-fan-out-to-the-observer-planes
                 (:instance s260-projected-expressions-denote
                   (table (s260-instrumented-ports)) (paths (s260-scalar-observer-fetch-paths bank)))
                 (:instance s260-projected-expressions-denote
                   (table (s260-instrumented-ports)) (paths (list (s260-scalar-fetch-enable-path bank))))
                 (:instance s260-repeated-expressions-evaluate-to-repeated-words
                   (n (len (s260-scalar-observer-fetch-paths bank)))
                   (x (car (s260-port-rhses (list (s260-scalar-fetch-enable-path bank)) (s260-instrumented-ports))))))
           :in-theory (union-theories '(s260-scalar-observer-fetch-fanout-checked-p s260-port-rhses
                         s260-port-values s260-pin svexlist-eval
                         (:e endp) (:e consp) car-cons cdr-cons endp atom cons-equal)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-scalar-fetch-enable-is-an-original-source-contact
  (implies (s260-scalar-key-p bank)
           (s260-original-name-p (s260-scalar-fetch-enable-path bank)))
  :hints (("Goal" :in-theory (union-theories '(s260-scalar-key-p member-equal
                          (:e s260-scalar-fetch-enable-path) (:e s260-original-name-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-scalar-observer-enable-at-the-physical-fetch-clock
  (b* ((p (list 1 rx))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (service (mv-nth 1 (s260-service-rise prior p fixed))))
    (implies (s260-scalar-key-p bank)
             (equal (s260-port-values (s260-scalar-observer-fetch-paths bank) pre)
                    (repeat (s260-scalar-width bank) (s260-scalar-sampled-fetch bank service)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-scalar-fetch-enable-is-an-original-source-contact
                 (:instance s260-scalar-observer-samples-the-uniform-fetch-enable
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-same-command-contact (path (s260-scalar-fetch-enable-path bank)) (pins (list 1 rx))))
           :in-theory (union-theories '(s260-scalar-sampled-fetch s260-scalar-fetch-enable-path
                         s260-core-pin s260-instrumented-rise
                         mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-common-scalar-fetch-enable-is-the-sampled-bit
  (implies (and (s260-scalar-key-p bank) (bitp en))
           (equal (s260-common-enable (repeat (s260-scalar-width bank) en)) en))
  :hints (("Goal" :cases ((equal en 0))
           :in-theory (union-theories '(s260-scalar-key-p bitp member-equal
                         (:e s260-scalar-width) (:e repeat) (:e s260-common-enable))
                                      (theory 'minimal-theory)))))

(defthmd s260-single-scalar-read-row-is-the-measured-fetch-register
  (implies (s260-scalar-key-p bank)
           (equal (s260-local-bank-rows (list (assoc-equal bank *s14-model-banks*)) nil pre post)
                  (s260-observed-lane
                    (s260-common-enable (s260-port-values (s260-scalar-observer-fetch-paths bank) pre))
                    bank (list bank)
                    (s260-pin-word (s260-scalar-sampled-word bank t post) (s260-scalar-width bank) t))))
  :hints (("Goal" :cases ((equal bank :token) (equal bank :ss) (equal bank :den)
                          (equal bank :a) (equal bank :b) (equal bank :c)
                          (equal bank :e) (equal bank :best) (equal bank :winner))
           :in-theory (union-theories '(s260-scalar-key-p s260-scalar-sampled-word s260-scalar-output-name
                         s260-local-bank-rows s260-observed-lane s260-core-pin s260-pin
                         (:e s260-scalar-observer-fetch-paths) (:e s260-scalar-width)
                         (:e string-append) (:e s260-scalar-fetch-ports) (:e svar) (:e assoc-equal) (:e nth) (:e equal) (:e eql)
                         member-equal (:e member-equal) binary-append endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-scalar-read-row-has-the-reference-enable
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (row (assoc-equal bank *s14-model-banks*))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
       (value (s260-pin-word (s260-scalar-sampled-word bank t post) (s260-scalar-width bank) t)))
    (implies (and (bitp rx) (s260-scalar-key-p bank)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-local-bank-rows (list row) nil pre post)
                    (if (and (equal (acl2::tp-get :age s) 0) rd)
                        (list (list bank (list bank) value))
                      nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-scalar-fetch-comes-from-the-actual-transaction
                 s260-scalar-observer-enable-at-the-physical-fetch-clock
                 (:instance s260-single-scalar-read-row-is-the-measured-fetch-register
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-common-scalar-fetch-enable-is-the-sampled-bit
                         s260-observed-lane s14-b (:e bitp) (:e equal) (:e eql) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Follow the tagged reference operands to the exact fetched integers.

(defthmd s260-canonical-scalar-address-resolves-to-itself
  (implies (and (s260-scalar-key-p (car arg))
                (equal arg (list (car arg))))
           (equal (acl2::tp-address arg env) arg))
  :hints (("Goal" :use ((:instance s260-scalar-key-is-a-named-operand (bank (car arg))))
           :expand ((acl2::tp-address arg env) (acl2::tp-indices (cdr arg) env))
           :in-theory (union-theories '(member-equal car-cons cdr-cons endp atom (:e equal))
                                      (theory 'minimal-theory)))))

(defthm s260-canonical-scalar-operands-resolve-to-named-keys
  (implies (and (s260-canonical-scalar-args-p args)
                (s260-scalar-key-p (car addr))
                (member-equal addr (strip-cars (acl2::tp-args args env ram rom tape))))
           (equal addr (list (car addr))))
  :hints (("Goal" :induct (acl2::tp-args args env ram rom tape)
           :in-theory (union-theories '(acl2::tp-args strip-cars member-equal s260-canonical-scalar-args-p
                                        s260-destination-address-bank-survives-resolution s260-canonical-scalar-address-resolves-to-itself
                                        (:e s260-scalar-key-p) (:e acl2::tp-address)
                                        car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm s260-active-direct-scalar-read-is-a-named-key
  (b* ((tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-scalar-key-p (car addr))
                  (member-equal addr (s260-direct-read-addresses tx)))
             (equal addr (list (car addr)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx 0))
                 (:instance s260-running-transaction-original-read-list
                   (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
                 (:instance s260-each-instruction-has-canonical-scalar-args
                   (code *s14-pc-insns*) (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance s260-canonical-scalar-operands-resolve-to-named-keys
                   (args (cddr (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed)))))
                   (env (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed))
                                                  (nth 5 (s260-saved-cursor prior fixed))
                                                  (nth 6 (s260-saved-cursor prior fixed))
                                                  (nth 7 (s260-saved-cursor prior fixed))
                                                  (nth 8 (s260-saved-cursor prior fixed))))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-site-transaction-for-cursor s260-site-explicit-arguments
                         s260-address-instruction (:e s260-canonical-scalar-program-p) (:e bitp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-a-scalar-key-is-a-stored-operand-bank
  (implies (s260-scalar-key-p bank)
           (s260-stored-operand-bank-p bank))
  :hints (("Goal" :in-theory (enable s260-scalar-key-p s260-stored-operand-bank-p member-equal))))

(defthmd s260-first-step-fetched-scalar-equals-the-exact-reference-word
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 fetch-rx))
       (post (mv-nth 2 (s260-instrumented-rise prior p fixed)))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp fetch-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (s260-scalar-key-p bank) (equal (acl2::tp-get :age s) 0)
                  (equal (car pair) (list bank)) (member-equal pair (cadr tx)))
             (equal (s260-pin-word (s260-scalar-sampled-word bank t post) (s260-scalar-width bank) t)
                    (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 fetch-rx)))))
                 (:instance s260-the-first-completion-edge-is-reached-with-matched-computation (finish-rx fetch-rx))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 stories260k-rtl-a-matching-latest-scalar-store-delivers-the-exact-signed-operand-at-the-observer
                 (:instance s260-the-last-store-to-a-read-register-matches-after-a-correct-retirement-prefix
                   (addr (list bank)) (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (edge origin) (rom (s260-trained-tensors)) (s running))
                 s260-a-scalar-key-is-a-stored-operand-bank)
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                         s260-most-recent-operand-store (:e equal) eq eql car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-scalar-fetch-row-equals-its-reference-word
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 fetch-rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
       (pair (assoc-equal rd (cadr tx))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp fetch-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (s260-scalar-key-p bank))
             (equal (s260-local-bank-rows (list (assoc-equal bank *s14-model-banks*)) nil pre post)
                    (if (and (equal (acl2::tp-get :age s) 0) rd)
                        (list (list bank rd (cadr pair)))
                      nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 fetch-rx)))))
                 (:instance s260-the-first-completion-edge-is-reached-with-matched-computation (finish-rx fetch-rx))
                 (:instance s260-aligned-scalar-read-row-has-the-reference-enable
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx fetch-rx)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-an-ordinary-selected-read-has-a-reference-pair
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                 (:instance s260-first-selected-read-is-a-member
                   (addresses (s260-direct-read-addresses
                               (acl2::m5d-inflight (s260-trained-tensors)
                                 (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                 (:instance s260-active-direct-scalar-read-is-a-named-key
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (addr (s260-first-ordinary-read bank (s260-direct-read-addresses
                           (acl2::m5d-inflight (s260-trained-tensors)
                             (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                 (:instance s260-first-step-fetched-scalar-equals-the-exact-reference-word
                   (pair (assoc-equal
                           (s260-first-ordinary-read bank (s260-direct-read-addresses
                             (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                           (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                   (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))))
           :in-theory (theory 'minimal-theory))))

; Collect the scalar and ordinary scratch rows in physical bank order.

(defun s260-reference-local-read-rows (banks tx age)
  (if (endp banks)
      nil
    (b* ((bank (caar banks))
         (rest (s260-reference-local-read-rows (cdr banks) tx age))
         (rd (and (equal age 0) (not (member-eq bank '(:kc :vc)))
                  (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))))
      (if rd (cons (list bank rd (cadr (assoc-equal rd (cadr tx)))) rest) rest))))

(defthmd s260-observer-local-read-rows-split-at-the-first-bank
  (equal (s260-local-bank-rows (cons row banks) nil pre post)
         (append (s260-local-bank-rows (list row) nil pre post)
                 (s260-local-bank-rows banks nil pre post)))
  :hints (("Goal" :expand ((s260-local-bank-rows (cons row banks) nil pre post)
                           (s260-local-bank-rows (list row) nil pre post)
                           (s260-local-bank-rows nil nil pre post))
           :in-theory (union-theories '(s260-observed-lane acl2::associativity-of-append
                                        binary-append (:e equal) (:e eql) (:e member-equal)
                                        car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-local-read-rows-split-at-the-first-bank
  (equal (s260-reference-local-read-rows (cons row banks) tx age)
         (append (s260-reference-local-read-rows (list row) tx age)
                 (s260-reference-local-read-rows banks tx age)))
  :hints (("Goal" :expand ((s260-reference-local-read-rows (cons row banks) tx age)
                           (s260-reference-local-read-rows (list row) tx age)
                           (s260-reference-local-read-rows nil tx age))
           :in-theory (union-theories '(s260-reference-local-read-rows member-equal binary-append
                                        car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-single-local-read-row-excludes-cache
  (implies (member-eq (car row) '(:kc :vc))
           (not (s260-local-bank-rows (list row) nil pre post)))
  :hints (("Goal" :expand ((s260-local-bank-rows (list row) nil pre post)
                           (s260-local-bank-rows nil nil pre post))
           :in-theory (union-theories '(member-equal car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-local-read-row-on-the-first-step-matches-the-reference-bank
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 fetch-rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp fetch-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-equal row *s14-model-banks*))
             (equal (s260-local-bank-rows (list row) nil pre post)
                    (s260-reference-local-read-rows (list row) tx (acl2::tp-get :age s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-local-bank-metadata-from-actual-model-bank-list
                 (:instance s260-first-step-ordinary-fetch-row-equals-its-reference-word (bank (car row)))
                 (:instance s260-first-step-scalar-fetch-row-equals-its-reference-word (bank (car row)))
                 (:instance s260-single-local-read-row-excludes-cache
                   (pre (mv-nth 1 (s260-instrumented-rise
                     (s260-state-after-pins segment launched (s260-source-configuration))
                     (list 1 fetch-rx) (s260-source-configuration))))
                   (post (mv-nth 2 (s260-instrumented-rise
                     (s260-state-after-pins segment launched (s260-source-configuration))
                     (list 1 fetch-rx) (s260-source-configuration))))))
           :expand ((:free (tx age) (s260-reference-local-read-rows (list row) tx age))
                    (:free (tx age) (s260-reference-local-read-rows nil tx age)))
           :in-theory (union-theories '(s260-reference-local-read-rows
                         member-equal (:e s260-local-bank-rows) (:e consp) (:e equal) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-local-read-rows-equal-the-reference-local-reads
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 fetch-rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp fetch-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (subsetp-equal banks *s14-model-banks*))
             (equal (s260-local-bank-rows banks nil pre post)
                    (s260-reference-local-read-rows banks (acl2::m5d-inflight rom s) (acl2::tp-get :age s)))))
  :hints (("Goal" :induct (len banks)
           :in-theory (union-theories '(len subsetp-equal binary-append
                         (:e s260-local-bank-rows) (:e s260-reference-local-read-rows)
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :use ((:instance s260-a-local-read-row-on-the-first-step-matches-the-reference-bank
                                   (row (car banks)))
                                (:instance s260-observer-local-read-rows-split-at-the-first-bank
                                   (row (car banks)) (banks (cdr banks))
                                   (pre (mv-nth 1 (s260-instrumented-rise
                                       (s260-state-after-pins segment launched (s260-source-configuration))
                                       (list 1 fetch-rx) (s260-source-configuration))))
                                   (post (mv-nth 2 (s260-instrumented-rise
                                       (s260-state-after-pins segment launched (s260-source-configuration))
                                       (list 1 fetch-rx) (s260-source-configuration)))))
                                (:instance s260-reference-local-read-rows-split-at-the-first-bank
                                   (row (car banks)) (banks (cdr banks))
                                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                                          (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                                   (age (acl2::tp-get :age
                                          (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
            :in-theory (union-theories '(len subsetp-equal endp atom car-cdr-elim)
                                       (theory 'minimal-theory)))
          ("Subgoal *1/2"
            :expand ((:free (pre post) (s260-local-bank-rows banks nil pre post))
                     (:free (tx age) (s260-reference-local-read-rows banks tx age)))
            :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))
