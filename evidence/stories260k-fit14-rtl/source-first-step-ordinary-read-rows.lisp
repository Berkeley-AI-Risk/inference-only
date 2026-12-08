(in-package "SV")

(include-book "source-first-step-stored-payloads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The fixed program never asks one operand bank for two distinct keys
; during a single fetch.

(defun s260-read-bank-uses-one-template-p (arg args)
  (if (endp args)
      t
    (and (implies (and (consp arg) (consp (car args))
                       (equal (s14-read-bank arg) (s14-read-bank (car args))))
                  (equal arg (car args)))
         (s260-read-bank-uses-one-template-p arg (cdr args)))))

(defun s260-instruction-read-templates-share-by-bank-p (args)
  (if (endp args)
      t
    (and (s260-read-bank-uses-one-template-p (car args) (cdr args))
         (s260-instruction-read-templates-share-by-bank-p (cdr args)))))

(defun s260-program-read-templates-share-by-bank-p (program)
  (if (endp program)
      t
    (and (s260-instruction-read-templates-share-by-bank-p (cddar program))
         (s260-program-read-templates-share-by-bank-p (cdr program)))))

(defthmd s260-instruction-has-only-one-operand-template-per-read-bank
  (implies (s260-program-read-templates-share-by-bank-p program)
           (s260-instruction-read-templates-share-by-bank-p (cddr (nth pc program))))
  :hints (("Goal" :induct (nth pc program)
           :in-theory (union-theories '(nth s260-program-read-templates-share-by-bank-p
                         (:e s260-instruction-read-templates-share-by-bank-p) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-same-bank-member-is-the-checked-template
  (implies (and (s260-read-bank-uses-one-template-p a args) (member-equal b args)
                (consp a) (consp b) (equal (s14-read-bank a) (s14-read-bank b)))
           (equal (equal a b) t))
  :hints (("Goal" :induct (len args)
           :in-theory (union-theories '(s260-read-bank-uses-one-template-p
                         len member-equal endp atom (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-checked-argument-list-has-one-template-for-each-bank
  (implies (and (s260-instruction-read-templates-share-by-bank-p args)
                (member-equal a args) (member-equal b args)
                (consp a) (consp b) (equal (s14-read-bank a) (s14-read-bank b)))
           (equal (equal a b) t))
  :hints (("Goal" :induct (len args)
           :in-theory (union-theories '(s260-instruction-read-templates-share-by-bank-p
                         s260-a-same-bank-member-is-the-checked-template
                         len member-equal endp atom (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :use ((:instance s260-a-same-bank-member-is-the-checked-template
                   (a (car args)) (b a) (args (cdr args)))
                 (:instance s260-a-same-bank-member-is-the-checked-template
                   (a (car args)) (b b) (args (cdr args)))))))

(defthm s260-same-bank-operands-of-a-fixed-source-instruction-use-the-same-template
  (b* ((args (cddr (s260-address-instruction pc))))
    (implies (and (member-equal a args) (member-equal b args)
                  (consp a) (consp b) (equal (s14-read-bank a) (s14-read-bank b)))
             (equal a b)))
  :hints (("Goal"
           :use ((:instance s260-instruction-has-only-one-operand-template-per-read-bank
                   (program *s14-pc-insns*))
                 (:instance s260-a-checked-argument-list-has-one-template-for-each-bank
                   (args (cddr (s260-address-instruction pc)))))
           :in-theory (union-theories '(s260-address-instruction
                         (:e s260-program-read-templates-share-by-bank-p) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; Connect each ordinary read row to its enabled address and operand word.

(defthmd s260-single-ordinary-read-row-is-the-measured-memory-port
  (implies (s260-ordinary-description bank)
           (equal (s260-local-bank-rows (list (assoc-equal bank *s14-model-banks*)) nil pre post)
                  (s260-observed-lane (car (s260-ordinary-controls bank pre))
                        bank (s260-address-from-pins bank (car (s260-ordinary-address-pair bank pre)))
                        (s260-pin-word (s260-ordinary-q bank post) (cadr (s260-ordinary-description bank)) t))))
  :hints (("Goal" :cases ((equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k)
                          (equal bank :v) (equal bank :out) (equal bank :score) (equal bank :prob)
                          (equal bank :max) (equal bank :sum) (equal bank :att) (equal bank :gate)
                          (equal bank :up) (equal bank :logit))
           :in-theory (union-theories '(s260-ordinary-description s260-ordinary-controls s260-ordinary-q
                         s260-ordinary-address-pair s260-local-bank-rows s260-core-pin s260-pin s260-port-values
                         s260-observed-lane (:e svar) (:e eql) (:e s260-array-port-paths) (:e s260-array-q-key) (:e assoc-equal) s260-run-nth-cons
                         assoc-equal eq (:e zp) (:e binary-+) (:e car) (:e cdr) (:e nth) (:e equal)
                         (:e consp) (:e member-equal) (:e endp) binary-append
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-ordinary-read-row-has-the-reference-address
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (bank-row (assoc-equal bank *s14-model-banks*))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
       (value (s260-pin-word (s260-ordinary-q bank post) (cadr (s260-ordinary-description bank)) t)))
    (implies (and (bitp rx) (s260-ordinary-description bank)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-local-bank-rows (list bank-row) nil pre post)
                    (if (and (equal (acl2::tp-get :age s) 0) rd)
                        (list (list bank rd value))
                      nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-ordinary-requests-on-the-real-transaction s260-ordinary-address-word-pair-on-running-machine
                 (:instance s260-selected-scratch-request-bits (tx (acl2::m5d-inflight rom s))
                   (age (acl2::tp-get :age s)))
                 s260-ordinary-port-group-exists-in-the-source
                 (:instance s260-original-groups-on-both-edges
                   (paths (s260-array-port-paths (car (s260-ordinary-description bank)))) (pins (list 1 rx)))
                 (:instance s260-single-ordinary-read-row-is-the-measured-memory-port
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-ordinary-controls s260-ordinary-address-pair s260-observed-lane
                         s260-ordinary-request s14-b (:e equal) (:e eql) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-before-last-read-contains-only-original-addresses
  (implies (member-equal addr (s260-before-last-read xs))
           (member-equal addr xs))
  :hints (("Goal" :induct (s260-before-last-read xs)
           :in-theory (union-theories '(s260-before-last-read member-equal endp atom
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-nonnil-key-in-stripped-arguments-is-an-associated-argument
  (implies (and key (member-equal key (strip-cars args)))
           (and (consp (assoc-equal key args))
                (member-equal (assoc-equal key args) args)
                (equal (car (assoc-equal key args)) key)))
  :hints (("Goal" :induct (len args)
           :in-theory (union-theories '(len strip-cars member-equal assoc-equal endp atom
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-ordinary-selected-read-has-a-reference-pair
  (b* ((rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
       (pair (assoc-equal rd (cadr tx))))
    (implies rd
             (and (consp pair) (member-equal pair (cadr tx)) (equal (car pair) rd)
                  (equal (car rd) bank))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-selected-read-is-a-member (addresses (s260-direct-read-addresses tx)))
                 (:instance s260-nonnil-key-in-stripped-arguments-is-an-associated-argument
                   (key (s260-first-ordinary-read bank (s260-direct-read-addresses tx))) (args (cadr tx)))
                 (:instance s260-before-last-read-contains-only-original-addresses
                   (addr (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
                   (xs (strip-cars (cadr tx)))))
           :in-theory (union-theories '(s260-direct-read-addresses) (theory 'minimal-theory)))))

(defthmd s260-ordinary-source-banks-have-scheduled-scratch-widths
  (implies (s260-ordinary-description bank)
           (and (acl2::m5d-scratch-type bank)
                (equal (s260-stored-operand-width bank) (cadr (s260-ordinary-description bank)))
                (posp (cadr (s260-ordinary-description bank)))
                (not (s260-scalar-key-p bank))))
  :hints (("Goal" :in-theory (enable s260-ordinary-description acl2::m5d-scratch-type
                                    s260-stored-operand-width s260-scalar-key-p member-equal assoc-equal)
           :do-not-induct t)))

(defthmd s260-ordinary-port-addresses-have-an-index
  (implies (s260-ordinary-address-p addr)
           (and (consp addr) (consp (cdr addr))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-nonempty-ordinary-bank (bank (car addr))))
           :in-theory (union-theories '(s260-ordinary-address-p s260-address-from-pins
                                        member-equal (:e equal) (:e consp) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-selected-first-step-ordinary-read-fits-its-source-width
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (s (s260-reference-after-pins segment origin rom running))
       (addr (car pair))
       (bank (car addr)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (consp (acl2::tp-get :plan s))
                  (s260-ordinary-description bank)
                  (member-equal pair (cadr (acl2::m5d-inflight rom s))))
             (signed-byte-p (cadr (s260-ordinary-description bank)) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-live-first-step-prefix-has-valid-source-tape-extent
                 (:instance s260-reference-pair-fields-for-ordinary-read
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-live-transaction-has-ordinary-key-geometry
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (rx 0)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (addr (car pair)))
                 (:instance s260-ordinary-port-addresses-have-an-index (addr (car pair)))
                 (:instance s260-ordinary-source-banks-have-scheduled-scratch-widths (bank (caar pair)))
                 (:instance s260-every-selected-scratch-pair-fits-the-source-read-port
                   (history (append history (cons (list 1 rx) segment))) (edge 1)
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                          (s260-source-configuration)))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                         s260-core-matches-running-model s260-last-position-agrees-with-tape
                         s260-reference-after-the-launch-and-running-segment (:e bitp))
                                      (theory 'minimal-theory)))))

(defthmd s260-ordinary-source-bank-is-a-stored-operand
  (implies (s260-ordinary-description bank) (s260-stored-operand-bank-p bank))
  :hints (("Goal" :in-theory (enable s260-ordinary-description s260-stored-operand-bank-p
                                    member-equal assoc-equal))))

(defthmd s260-first-step-ordinary-fetch-row-equals-its-reference-word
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
                  (s260-ordinary-description bank))
             (equal (s260-local-bank-rows (list (assoc-equal bank *s14-model-banks*)) nil pre post)
                    (if (and (equal (acl2::tp-get :age s) 0) rd)
                        (list (list bank rd (cadr pair)))
                      nil))))
  :hints (("Goal" :do-not '(preprocess)
           :cases ((equal (acl2::tp-get :age (s260-reference-after-pins segment origin
                                              (s260-trained-tensors) running)) 0))
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 fetch-rx)))))
                 (:instance s260-the-first-completion-edge-is-reached-with-matched-computation (finish-rx fetch-rx))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-an-aligned-ordinary-read-row-has-the-reference-address
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx fetch-rx)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-an-ordinary-selected-read-has-a-reference-pair
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
           :in-theory (theory 'minimal-theory))
          ("Subgoal 1"
           :use ((:instance s260-a-selected-first-step-ordinary-read-fits-its-source-width
                   (pair (assoc-equal
                           (s260-first-ordinary-read bank (s260-direct-read-addresses
                             (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                           (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                  (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                 (:instance stories260k-rtl-every-ordinary-fetch-after-first-step-returns-reference-operand-bits-exactly-when-its-latest-stored-result-matched
                   (rom (s260-trained-tensors))
                   (pair (assoc-equal
                           (s260-first-ordinary-read bank (s260-direct-read-addresses
                             (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                           (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                  (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                 (:instance s260-the-last-store-to-a-read-register-matches-after-a-correct-retirement-prefix
                   (addr (s260-first-ordinary-read bank (s260-direct-read-addresses
                           (acl2::m5d-inflight (s260-trained-tensors)
                             (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (edge origin) (rom (s260-trained-tensors)) (s running))
                 s260-ordinary-source-banks-have-scheduled-scratch-widths
                 s260-ordinary-source-bank-is-a-stored-operand)
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                         s260-most-recent-operand-store s260-observing-a-signed-word-restores-its-exact-value
                         (:e equal) eq eql)
                                      (theory 'minimal-theory)))))
