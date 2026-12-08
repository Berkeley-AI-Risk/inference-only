(in-package "SV")

(include-book "source-cached-step-first-fetch-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Keep the observed reads while the current instruction is active.

(defthmd s260-the-observer-keeps-read-rows-on-a-live-clock
  (b* ((pc (s260-core-pin "pc" pre))
       (roles (cadr (and (natp pc) (nth pc *s260-mux-roles*))))
       (rows (s260-source-access-rows nil pre post))
       (reads (s260-reorder-source-reads roles rows))
       (age (s260-core-pin "age" pre)))
    (implies (and (equal (s260-pin "rst_n" pre) 1)
                  (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0)
                  (equal (s260-pin "busy" pre) 1))
             (equal (mv-nth 1 (s260-observe-source-edge pre post edge ghost))
                    (list (car ghost) (append (if (equal age 0) nil (cadr ghost)) reads)))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(s260-observe-source-edge mv-nth eql binary-append
                                        (:e equal) (:e car) (:e cdr) (:e consp)
                                        (:e zp) (:e binary-+) (:e unary--)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defund s260-reference-slot-fetch-rows (pc age tx)
  (s260-reorder-source-reads (cadr (nth pc *s260-mux-roles*))
                             (s260-reference-read-port-rows pc age tx)))

(defthmd s260-aligned-cached-fetch-keeps-the-reference-rows-for-issue
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment)))
       (pc (nth 2 (s260-saved-cursor before fixed)))
       (age (acl2::tp-get :age s))
       (rows (s260-reference-slot-fetch-rows pc age (acl2::m5d-inflight rom s))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-equal age '(0 1)))
             (equal (mv-nth 1 (s260-observe-source-edge pre post edge ghost))
                    (list (car ghost) (append (if (equal age 0) nil (cadr ghost)) rows)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-fetch-clock-has-only-read-effects
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance stories260k-rtl-the-cached-source-observer-reads-exactly-the-reference-port-rows
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-running-register-limits-for-bank-strobes
                   (q (s260-saved-cursor
                        (s260-state-after-pins segment
                          (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                          (s260-source-configuration))
                        (s260-source-configuration))))
                 (:instance s260-the-instrumented-program-counter-is-the-saved-cursor
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx))
                 (:instance s260-middle-clock-samples-the-live-reference-age
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-age-and-busy-are-the-two-observed-fields
                   (pre (mv-nth 1 (s260-instrumented-rise
                         (s260-state-after-pins segment
                           (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                           (s260-source-configuration))
                         (list 1 finish-rx) (s260-source-configuration)))))
                 (:instance s260-the-observer-keeps-read-rows-on-a-live-clock
                   (pre (mv-nth 1 (s260-instrumented-rise
                         (s260-state-after-pins segment
                           (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                           (s260-source-configuration))
                         (list 1 finish-rx) (s260-source-configuration))))
                   (post (mv-nth 2 (s260-instrumented-rise
                           (s260-state-after-pins segment
                             (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                             (s260-source-configuration))
                           (list 1 finish-rx) (s260-source-configuration))))
                   (edge (+ origin (len segment)))))
           :in-theory (union-theories '(s260-reference-slot-fetch-rows (:e equal) (:e consp)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

; Check the operand addresses recovered at each source instruction.

(defun s260-issue-addresses-from-fetch-rows (roles rows)
  (if (endp roles)
      nil
    (b* ((bank (car roles))
         (row (assoc-equal bank rows))
         (addr (if (eq bank :immediate) :immediate
                 (if row (cadr row) (list :missing-fetch bank)))))
      (cons addr (s260-issue-addresses-from-fetch-rows (cdr roles) rows)))))

(defthmd s260-the-observer-issue-addresses-come-from-its-fetch-rows
  (equal (strip-cars (s260-observed-args roles rows words op pre))
         (s260-issue-addresses-from-fetch-rows roles rows))
  :hints (("Goal" :induct (s260-observed-args roles rows words op pre)
           :in-theory (union-theories '(s260-observed-args s260-issue-addresses-from-fetch-rows
                                        strip-cars eq endp atom car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defund s260-reference-slot-saved-reads (pc tx)
  (append (s260-reference-slot-fetch-rows pc 0 tx)
          (s260-reference-slot-fetch-rows pc 1 tx)))

(deftheory s260-issue-address-site-reduction
  (union-theories
    '(s260-issue-addresses-from-fetch-rows s260-reference-slot-saved-reads
      s260-reference-slot-fetch-rows s260-reorder-source-reads remove1-equal)
    (theory 's260-first-fetch-site-reduction)))

(defun s260-issue-address-site-theorem-name (pc)
  (acl2::packn-pos (list 's260-issue-addresses-at- pc) 's260-issue-address-site-theorem-name))

(defun s260-issue-address-site-events (pcs)
  (if (endp pcs)
      nil
    (let ((pc (car pcs)))
      (cons
        `(defthmd ,(s260-issue-address-site-theorem-name pc)
           (b* ((tx (s260-model-transaction-at-source-site ,pc i j k ell pos ram rom tape)))
             (equal (s260-issue-addresses-from-fetch-rows
                      (cadr (nth ,pc *s260-mux-roles*))
                      (s260-reference-slot-saved-reads ,pc tx))
                    (strip-cars (cadr tx))))
           :hints (("Goal" :do-not '(preprocess)
                    :in-theory (theory 's260-issue-address-site-reduction))))
        (s260-issue-address-site-events (cdr pcs))))))

(defun s260-issue-address-site-theorem-names (pcs)
  (if (endp pcs)
      nil
    (cons (s260-issue-address-site-theorem-name (car pcs))
          (s260-issue-address-site-theorem-names (cdr pcs)))))

(make-event
  (cons 'progn (s260-issue-address-site-events (s260-program-counters-below 104))))

(make-event
  (let* ((pcs (s260-program-counters-below 104))
         (lemmas (s260-issue-address-site-theorem-names pcs)))
    `(defthmd s260-issue-addresses-recover-the-reference-keys-at-every-program-site
       (b* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
         (implies (and (natp pc) (< pc 104))
                  (equal (s260-issue-addresses-from-fetch-rows
                           (cadr (nth pc *s260-mux-roles*))
                           (s260-reference-slot-saved-reads pc tx))
                         (strip-cars (cadr tx)))))
       :hints (("Goal" :do-not '(preprocess)
                :use ((:instance s260-each-in-range-natural-is-a-program-counter-below-the-limit (n 104)))
                :in-theory (union-theories '(,@lemmas member-equal
                                             (:e s260-program-counters-below) (:e nfix)
                                             (:e consp) (:e equal) endp atom car-cons cdr-cons)
                                           (theory 'minimal-theory)))))))

; The two fetch clocks build the saved read list used on the issue clock.

(defthmd s260-a-cached-issue-after-two-fetches-has-the-exact-saved-read-rows
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (fetch-pin (list 1 fetch-rx)) (wait-pin (list 1 wait-rx))
       (after-fetch (append prefix (list fetch-pin)))
       (after-wait (append after-fetch (list wait-pin)))
       (at-fetch (s260-state-after-pins prefix launched fixed))
       (model (s260-reference-after-pins prefix origin rom running))
       (q (s260-saved-cursor at-fetch fixed))
       (tx (acl2::m5d-inflight rom model))
       ((mv at-wait pre0 post0) (s260-instrumented-rise at-fetch fetch-pin fixed))
       ((mv & pre1 post1) (s260-instrumented-rise at-wait wait-pin fixed))
       (edge (+ origin (len prefix)))
       (g1 (mv-nth 1 (s260-observe-source-edge pre0 post0 edge ghost)))
       (g2 (mv-nth 1 (s260-observe-source-edge pre1 post1 (+ origin (len after-fetch)) g1))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx)
                  (s260-reference-running-input-p after-wait origin rom running)
                  (equal (acl2::tp-get :age model) 0))
             (equal g2 (list (car ghost) (s260-reference-slot-saved-reads (nth 2 q) tx)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors))
                   (a (append prefix (list (list 1 fetch-rx)))) (b (list (list 1 wait-rx))))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment prefix) (finish-rx fetch-rx)
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-synchronized-intake-clock
                   (prior (s260-state-after-pins prefix
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx fetch-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) running))
                   (edge (+ origin (len prefix))))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prior (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))))
                   (fixed (s260-source-configuration)) (p (list 1 fetch-rx)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (p (list 1 fetch-rx)) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-aligned-cached-fetch-keeps-the-reference-rows-for-issue
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-aligned-cached-fetch-keeps-the-reference-rows-for-issue
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx)
                   (ghost (mv-nth 1
                            (s260-observe-source-edge
                              (mv-nth 1 (s260-instrumented-rise
                                (s260-state-after-pins prefix
                                  (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                                  (s260-source-configuration))
                                (list 1 fetch-rx) (s260-source-configuration)))
                              (mv-nth 2 (s260-instrumented-rise
                                (s260-state-after-pins prefix
                                  (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                                  (s260-source-configuration))
                                (list 1 fetch-rx) (s260-source-configuration)))
                              (+ origin (len prefix)) ghost)))))
           :in-theory (union-theories '(s260-same-service-state s260-reference-slot-saved-reads
                                        binary-append (:e true-listp) (:e equal) (:e natp) (:e <)
                                        acl2::true-listp-of-append
                                        (:e binary-+) (:e member-equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; The saved reads supply the reference input addresses.

(defthmd s260-an-aligned-issue-uses-the-reference-operand-addresses-from-saved-reads
  (b* ((q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s))
       (roles (cadr (nth pc *s260-mux-roles*)))
       (rows (s260-reference-slot-saved-reads pc tx)))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (equal (strip-cars (s260-observed-args roles rows words (car tx) pre))
                    (strip-cars (cadr tx)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-progress-domain-at-an-aligned-source-clock
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx 0))
                 (:instance s260-issue-addresses-recover-the-reference-keys-at-every-program-site
                   (pc (nth 2 (s260-saved-cursor prior fixed)))
                   (i (nth 4 (s260-saved-cursor prior fixed)))
                   (j (nth 5 (s260-saved-cursor prior fixed)))
                   (k (nth 6 (s260-saved-cursor prior fixed)))
                   (ell (nth 7 (s260-saved-cursor prior fixed)))
                   (pos (nth 8 (s260-saved-cursor prior fixed)))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-site-transaction-for-cursor
                                        s260-the-observer-issue-addresses-come-from-its-fetch-rows (:e bitp))
                                      (theory 'minimal-theory)))))

; The measured destination port supplies the reference output address.

(defund s260-destination-key-from-its-issue-port (bank pre)
  (let ((ports (assoc-equal bank *s14-bank-address-ports*)))
    (if ports
        (s260-address-from-pins bank (s260-core-pin (caddr ports) pre))
      (list bank))))

(defun s260-issue-target-site-theorem-name (pc)
  (acl2::packn-pos (list 's260-issue-target-at- pc) 's260-issue-target-site-theorem-name))

(defun s260-issue-target-site-events (pcs)
  (if (endp pcs)
      nil
    (let ((pc (car pcs)))
      (cons
        `(defthmd ,(s260-issue-target-site-theorem-name pc)
           (equal (s260-source-issue-target ,pc pre)
                  (s260-destination-key-from-its-issue-port (caadr (s260-address-instruction ,pc)) pre))
           :hints (("Goal" :do-not '(preprocess)
                    :in-theory (union-theories '(s260-source-issue-target s260-observed-destinations
                                                 s260-destination-key-from-its-issue-port
                                                 assoc-equal endp atom car-cons cdr-cons
                                                 (:e natp) (:e <) (:e nth) (:e s260-address-instruction)
                                                 (:e consp) (:e cons) (:e equal) (:e car) (:e cdr))
                                               (theory 'minimal-theory)))))
        (s260-issue-target-site-events (cdr pcs))))))

(defun s260-issue-target-site-theorem-names (pcs)
  (if (endp pcs)
      nil
    (cons (s260-issue-target-site-theorem-name (car pcs))
          (s260-issue-target-site-theorem-names (cdr pcs)))))

(make-event
  (cons 'progn (s260-issue-target-site-events (s260-program-counters-below 104))))

(make-event
  (let* ((pcs (s260-program-counters-below 104))
         (lemmas (s260-issue-target-site-theorem-names pcs)))
    `(defthmd s260-the-issue-observer-selects-the-destination-bank-at-every-program-site
       (implies (and (natp pc) (< pc 104))
                (equal (s260-source-issue-target pc pre)
                       (s260-destination-key-from-its-issue-port (caadr (s260-address-instruction pc)) pre)))
       :hints (("Goal" :do-not '(preprocess)
                :use ((:instance s260-each-in-range-natural-is-a-program-counter-below-the-limit (n 104)))
                :in-theory (union-theories '(,@lemmas member-equal
                                             (:e s260-program-counters-below) (:e nfix)
                                             (:e consp) (:e equal) endp atom car-cons cdr-cons)
                                           (theory 'minimal-theory)))))))

(defthmd s260-known-destination-bank-has-exactly-one-issue-port-kind
  (implies (member-equal bank (strip-cars *s14-model-banks*))
           (and (or (s260-scalar-key-p bank) (s260-ordinary-description bank)
                    (member-eq bank '(:kc :vc)))
                (iff (assoc-equal bank *s14-bank-address-ports*) (not (s260-scalar-key-p bank)))))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e strip-cars) (:e member-equal)
                                             (:e assoc-equal) (:e s260-scalar-key-p)
                                             (:e s260-ordinary-description) (:e equal))
                                           (theory 'minimal-theory)))))

(defthmd s260-cache-destination-port-pair-includes-the-issue-address-pin
  (implies (member-equal bank '(:kc :vc))
           (equal (cadr (s260-port-values (s260-cache-bank-address-paths bank) pre))
                  (s260-core-pin (caddr (assoc-equal bank *s14-bank-address-ports*)) pre)))
  :hints (("Goal" :cases ((equal bank :kc))
           :in-theory (union-theories '(member-equal s260-port-values s260-core-pin s260-pin
                                        (:e assoc-equal) (:e s260-cache-bank-address-paths)
                                        (:e cons) (:e car) (:e cdr) (:e consp) (:e equal) (:e svar)
                                        car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-running-transaction-uses-the-instruction-destination-bank
  (implies (s260-core-matches-running-model prior fixed s rom)
           (equal (car (nth 2 (acl2::m5d-inflight rom s)))
                  (caadr (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cache-transaction-read-and-write-banks (bank :kc) (rx 0))
                 (:instance s260-current-reference-instruction-is-the-source-site (q (s260-saved-cursor prior fixed))))
           :in-theory (union-theories '(s260-core-matches-running-model (:e bitp) (:e member-equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-aligned-issue-target-is-the-reference-destination
  (b* ((pins (list 1 rx))
       (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (service (mv-nth 1 (s260-service-rise prior pins fixed)))
       (dst (nth 2 (acl2::m5d-inflight rom s)))
       (pc (nth 2 (s260-saved-cursor prior fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-source-issue-target pc pre) dst)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-progress-domain-at-an-aligned-source-clock
                 s260-a-running-transaction-uses-the-instruction-destination-bank
                 s260-active-reference-write-selects-a-known-destination-bank
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-the-issue-observer-selects-the-destination-bank-at-every-program-site
                   (pc (nth 2 (s260-saved-cursor prior fixed)))
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-known-destination-bank-has-exactly-one-issue-port-kind
                   (bank (car (nth 2 (acl2::m5d-inflight rom s)))))
                 (:instance s260-active-scalar-destination-is-a-singleton-key
                   (bank (car (nth 2 (acl2::m5d-inflight rom s)))))
                 (:instance s260-ordinary-writeback-gate-and-address-are-the-reference-destination
                   (bank (car (nth 2 (acl2::m5d-inflight rom s)))))
                 (:instance stories260k-rtl-cache-requests-and-addresses-follow-the-running-reference-transaction
                   (bank (car (nth 2 (acl2::m5d-inflight rom s)))))
                 (:instance s260-cache-destination-port-pair-includes-the-issue-address-pin
                   (bank (car (nth 2 (acl2::m5d-inflight rom s))))
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 s260-live-reference-cache-keys-are-in-range
                 (:instance s260-cache-write-logical-address-round-trip (addr (nth 2 (acl2::m5d-inflight rom s)))))
           :in-theory (union-theories '(s260-destination-key-from-its-issue-port)
                                      (theory 'minimal-theory)))))
