(in-package "SV")

(include-book "source-cached-step-interior-records" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-local-read-rows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The actual fetch register contains the signed reference operand at its source width.

(defthmd s260-the-cached-fetch-has-its-original-history-and-measured-cursor
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (model (s260-reference-after-pins segment origin rom running))
       (whole (append segment (list (list 1 finish-rx))))
       (q (s260-saved-cursor (s260-state-after-pins segment launched fixed) fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (and (equal model (s260-reference-after-pins (append history segment) 1 rom (acl2::tp-reset)))
                  (s14-progress-domain q)
                  (equal (acl2::m5d-reference-cursor model) (acl2::m5d-logical-cursor q))
                  (equal (len (acl2::tp-get :tape model)) (1+ (nth 9 q))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-live-cached-coordinate-identifies-the-exact-trained-transaction
                 (:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history (prefix segment)))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-matching-running-prefix-p
                                        s260-core-matches-running-model acl2::commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-ordinary-operand-has-a-scheduled-scratch-address
  (b* ((addr (car pair)) (bank (car addr)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-ordinary-description bank)
                  (member-equal pair (cadr (acl2::m5d-inflight rom s))))
             (and (consp addr) (consp (cdr addr)) (acl2::m5d-scratch-type bank))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-pair-fields-for-ordinary-read
                 (:instance s260-live-transaction-has-ordinary-key-geometry (rx 0) (addr (car pair)))
                 (:instance s260-ordinary-port-addresses-have-an-index (addr (car pair)))
                 (:instance s260-ordinary-source-banks-have-scheduled-scratch-widths (bank (caar pair))))
           :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-a-reached-cached-ordinary-read-fits-its-source-port
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (whole (append segment (list (list 1 finish-rx))))
       (bank (caar pair)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-ordinary-description bank)
                  (member-equal pair (cadr (acl2::m5d-inflight rom model))))
             (signed-byte-p (s260-stored-operand-width bank) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                 (:instance s260-an-aligned-ordinary-operand-has-a-scheduled-scratch-address
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-every-selected-scratch-pair-fits-the-source-read-port
                   (history (append history segment)) (edge 1)
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                         (s260-source-configuration)))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-cached-local-fetch-delivers-the-signed-reference-operand
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (post (mv-nth 2 (s260-instrumented-rise before p fixed)))
       (addr (car pair)) (bank (car addr))
       (width (s260-stored-operand-width bank)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (equal (acl2::tp-get :age model) 0)
                  (member-equal pair (cadr (acl2::m5d-inflight rom model)))
                  (or (s260-ordinary-description bank)
                      (and (s260-scalar-key-p bank) (equal addr (list bank)))))
             (equal (s260-pin-word (s260-stored-operand-pin bank post) width t)
                    (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-reached-cached-transaction-fits-the-source-scalar-fields
                 s260-a-reached-cached-ordinary-read-fits-its-source-port
                 (:instance s260-a-matched-cold-safe-prefix-supplies-the-latest-stored-operand
                   (prefix segment) (initial launched) (rx finish-rx)
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-a-scalar-key-is-a-stored-operand-bank (bank (caar pair)))
                 (:instance s260-ordinary-source-bank-is-a-stored-operand (bank (caar pair)))
                 (:instance s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers
                   (bank (caar pair)) (snapshot nil))
                 (:instance s260-fitted-transaction-fits-the-source-scalar-fields
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                                            (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (bank (caar pair)))
                 (:instance s260-observing-a-signed-word-restores-its-exact-value
                   (width (s260-stored-operand-width (caar pair))) (value (cadr pair))))
           :in-theory (union-theories '(s260-cached-step-origin-p acl2::commutativity-of-+
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

; The enabled scalar and scratch rows have the reference keys and values in bank order.

(defthmd s260-cached-scalar-fetch-row-equals-its-reference-word
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
       (pair (assoc-equal rd (cadr tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (s260-scalar-key-p bank))
             (equal (s260-local-bank-rows (list (assoc-equal bank *s14-model-banks*)) nil pre post)
                    (if (and (equal (acl2::tp-get :age s) 0) rd)
                        (list (list bank rd (cadr pair)))
                      nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-aligned-scalar-read-row-has-the-reference-enable
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx finish-rx)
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
                 (:instance s260-a-cached-local-fetch-delivers-the-signed-reference-operand
                   (pair (assoc-equal
                           (s260-first-ordinary-read bank (s260-direct-read-addresses
                             (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                           (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                   (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                 s260-a-scalar-key-is-a-stored-operand-bank
                 (:instance s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers
                   (snapshot (mv-nth 2 (s260-instrumented-rise
                                         (s260-state-after-pins segment launched (s260-source-configuration))
                                         (list 1 finish-rx) (s260-source-configuration))))))
           :in-theory (union-theories '(car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))

(defthmd s260-cached-ordinary-fetch-row-equals-its-reference-word
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
       (pair (assoc-equal rd (cadr tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (s260-ordinary-description bank))
             (equal (s260-local-bank-rows (list (assoc-equal bank *s14-model-banks*)) nil pre post)
                    (if (and (equal (acl2::tp-get :age s) 0) rd)
                        (list (list bank rd (cadr pair)))
                      nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-an-aligned-ordinary-read-row-has-the-reference-address
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx finish-rx)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-an-ordinary-selected-read-has-a-reference-pair
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                 (:instance s260-first-selected-read-is-a-member
                   (addresses (s260-direct-read-addresses
                               (acl2::m5d-inflight (s260-trained-tensors)
                                 (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                 (:instance s260-a-cached-local-fetch-delivers-the-signed-reference-operand
                   (pair (assoc-equal
                           (s260-first-ordinary-read bank (s260-direct-read-addresses
                             (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                           (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                   (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                 s260-ordinary-source-bank-is-a-stored-operand
                 (:instance s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers
                   (snapshot (mv-nth 2 (s260-instrumented-rise
                                         (s260-state-after-pins segment launched (s260-source-configuration))
                                         (list 1 finish-rx) (s260-source-configuration))))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-cached-local-read-row-matches-the-reference-bank
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-equal row *s14-model-banks*))
             (equal (s260-local-bank-rows (list row) nil pre post)
                    (s260-reference-local-read-rows (list row) tx (acl2::tp-get :age s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-local-bank-metadata-from-actual-model-bank-list
                 (:instance s260-cached-ordinary-fetch-row-equals-its-reference-word (bank (car row)))
                 (:instance s260-cached-scalar-fetch-row-equals-its-reference-word (bank (car row)))
                 (:instance s260-single-local-read-row-excludes-cache
                   (pre (mv-nth 1 (s260-instrumented-rise
                     (s260-state-after-pins segment launched (s260-source-configuration))
                     (list 1 finish-rx) (s260-source-configuration))))
                   (post (mv-nth 2 (s260-instrumented-rise
                     (s260-state-after-pins segment launched (s260-source-configuration))
                     (list 1 finish-rx) (s260-source-configuration))))))
           :expand ((:free (tx age) (s260-reference-local-read-rows (list row) tx age))
                    (:free (tx age) (s260-reference-local-read-rows nil tx age)))
           :in-theory (union-theories '(s260-reference-local-read-rows
                         member-equal (:e s260-local-bank-rows) (:e consp) (:e equal) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd stories260k-rtl-every-cached-local-read-row-matches-the-reference
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (subsetp-equal banks *s14-model-banks*))
             (equal (s260-local-bank-rows banks nil pre post)
                    (s260-reference-local-read-rows banks (acl2::m5d-inflight rom s) (acl2::tp-get :age s)))))
  :hints (("Goal" :induct (len banks)
           :in-theory (union-theories '(len subsetp-equal binary-append
                         (:e s260-local-bank-rows) (:e s260-reference-local-read-rows)
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :use ((:instance s260-a-cached-local-read-row-matches-the-reference-bank
                                   (row (car banks)))
                                (:instance s260-observer-local-read-rows-split-at-the-first-bank
                                   (row (car banks)) (banks (cdr banks))
                                   (pre (mv-nth 1 (s260-instrumented-rise
                                       (s260-state-after-pins segment launched (s260-source-configuration))
                                       (list 1 finish-rx) (s260-source-configuration))))
                                   (post (mv-nth 2 (s260-instrumented-rise
                                       (s260-state-after-pins segment launched (s260-source-configuration))
                                       (list 1 finish-rx) (s260-source-configuration)))))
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
