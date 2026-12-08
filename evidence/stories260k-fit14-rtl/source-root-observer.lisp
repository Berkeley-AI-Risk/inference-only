(in-package "SV")

(include-book "source-first-root-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-den-enable-pins () (s260-scalar-fetch-ports 48 "den_operand_bit"))
(defund s260-root-quiet-pins ()
 (list* "respond" '("core" . "multiply") (set-difference-equal (s260-cancel-pre-paths)
     (append '(("core" . "issue") ("core" . "store") ("core" . "den_fetch") ("core" "root" . "request_valid_i") ("core" "root" . "response_ready_i")) (s260-den-enable-pins)))))
(defund s260-root-monitor-pins () (append (s260-root-quiet-pins) (s260-den-enable-pins)))
(defund s260-root-monitor-values (fetch) (append (repeat (len (s260-root-quiet-pins)) 0) (repeat 48 fetch)))
(defund s260-root-monitor-comparison (pc)
 (svex-rewrite-top (s260-transfer-claim (s260-root-mode-expressions) (list 1 0 pc 0 0) (s260-copy-observables (s260-root-monitor-pins) nil) (s260-root-monitor-values (car (s260-copy-observables '(("core" . "den_fetch")) nil))))))
(local (make-event (s260-lrat-equality-event '*s260-root-monitor-5* (s260-root-monitor-comparison 5) -1)))
(local (defthmd s260-root-monitor-site-5 (equal (svex-eval (s260-root-monitor-comparison 5) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-root-monitor-comparison 5)) (b -1) (proof *s260-root-monitor-5*)))
  :in-theory (union-theories '((:e s260-root-monitor-comparison) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory))))))
(local (make-event (s260-lrat-equality-event '*s260-root-monitor-62* (s260-root-monitor-comparison 62) -1)))
(local (defthmd s260-root-monitor-site-62 (equal (svex-eval (s260-root-monitor-comparison 62) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-root-monitor-comparison 62)) (b -1) (proof *s260-root-monitor-62*)))
  :in-theory (union-theories '((:e s260-root-monitor-comparison) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory))))))
(local (make-event (s260-lrat-equality-event '*s260-root-monitor-93* (s260-root-monitor-comparison 93) -1)))
(local (defthmd s260-root-monitor-site-93 (equal (svex-eval (s260-root-monitor-comparison 93) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-root-monitor-comparison 93)) (b -1) (proof *s260-root-monitor-93*)))
  :in-theory (union-theories '((:e s260-root-monitor-comparison) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory))))))
(defthmd s260-root-monitor-all-sites
 (implies (member-equal pc '(5 62 93)) (equal (svex-eval (s260-root-monitor-comparison pc) env) -1))
 :hints (("Goal" :use (s260-root-monitor-site-5 s260-root-monitor-site-62 s260-root-monitor-site-93)
   :in-theory (union-theories '(member-equal endp atom (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory)))))
(defthmd s260-root-monitor-paths-exist
 (and (s260-projected-paths-known-p (s260-root-monitor-pins) (s260-instrumented-ports))
      (s260-projected-paths-known-p '(("core" . "den_fetch")) (s260-instrumented-ports))
      (equal (len (s260-den-enable-pins)) 48) (equal (len (s260-copy-observables '(("core" . "den_fetch")) nil)) 1))
 :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-projected-paths-known-p) (:e s260-copy-observables)
     (:e s260-root-monitor-pins) (:e s260-den-enable-pins) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-append-empty-to-port-list
 (implies (true-listp xs) (equal (append xs nil) xs))
 :hints (("Goal" :induct (len xs))))
(defthmd s260-root-monitor-sample
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (lo (s260-driving-env prior 0 1 rx fixed)))
 (implies (bitp rx)
     (and (equal (svex-eval (car (s260-copy-observables '(("core" . "den_fetch")) nil)) lo) (s260-core-pin "den_fetch" pre))
          (equal (svexlist-eval (s260-copy-observables (s260-root-monitor-pins) nil) lo) (s260-port-values (s260-root-monitor-pins) pre)))))
 :hints (("Goal" :use (s260-root-monitor-paths-exist s260-rms-contacts-checked
    (:instance s260-edge-contact-exprs-denote (low (s260-root-monitor-pins)) (high nil))
    (:instance s260-edge-contact-exprs-denote (low '(("core" . "den_fetch"))) (high nil))
    (:instance s260-first-eval-of-length-one (xs (s260-copy-observables '(("core" . "den_fetch")) nil)) (env (s260-driving-env prior 0 1 rx fixed))))
 :in-theory (union-theories '(s260-append-empty-to-port-list s260-port-words-shape s260-copy-observables s260-core-pin s260-port-values s260-pin binary-append endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-evaluate-root-monitor-words
 (equal (svexlist-eval (s260-root-monitor-values fetch) env) (s260-root-monitor-values (svex-eval fetch env)))
 :hints (("Goal" :in-theory (union-theories '(s260-root-monitor-values svexlist-eval-of-append s260-evaluate-same-contact-forty-eight-times
      s260-evaluate-list-of-integers (:e integer-listp) (:e s260-root-quiet-pins) (:e len) (:e repeat)) (theory 'minimal-theory)))))
(defthmd s260-root-monitor-checks-every-other-enable
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
 (implies (and (bitp rx) (integerp age) (member-equal pc '(5 62 93)) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0)))
    (equal (s260-port-values (s260-root-monitor-pins) pre) (s260-root-monitor-values (s260-core-pin "den_fetch" pre)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-root-monitor-sample s260-root-mode-integer-constants s260-root-mode-reduces-to-integer-controls
    (:instance s260-root-monitor-all-sites (env (s260-driving-env prior 0 1 rx fixed)))
    (:instance s260-transfer-claim-denotes (contacts (s260-root-mode-expressions)) (words (list 1 0 pc 0 0)) (xs (s260-copy-observables (s260-root-monitor-pins) nil)) (ys (s260-root-monitor-values (car (s260-copy-observables '(("core" . "den_fetch")) nil)))) (env (s260-driving-env prior 0 1 rx fixed))))
  :in-theory (union-theories '(s260-root-monitor-comparison s260-evaluate-root-monitor-words svex-rewrite-top-correct) (theory 'minimal-theory)))))
(defthmd s260-root-monitor-flags-from-the-clock
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
 (implies (and (bitp rx) (integerp age) (member-equal pc '(5 62 93)) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0)))
     (and (s260-zero-pins-p (s260-root-quiet-pins) pre)
          (equal (s260-port-values (s260-den-enable-pins) pre) (repeat 48 (if (equal age 0) 1 0))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-root-monitor-checks-every-other-enable s260-root-physical-control-and-data-pins
    (:instance s260-zero-words-imply-quiet (paths (s260-root-quiet-pins)) (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (:instance s260-split-port-groups (a (s260-port-values (s260-root-quiet-pins) (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (repeat (len (s260-root-quiet-pins)) 0))
       (tail (s260-port-values (s260-den-enable-pins) (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (rest (repeat 48 (s260-core-pin "den_fetch" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))))
   :in-theory (union-theories '(s260-root-monitor-values s260-root-monitor-pins s260-port-values-append s260-port-words-shape s260-repeated-words-shape
     nfix natp (:type-prescription len)) (theory 'minimal-theory)))))

(defund s260-root-quiet-path-p (path) (member-equal path (s260-root-quiet-pins)))
(defund s260-root-quiet-paths-p (paths) (subsetp-equal paths (s260-root-quiet-pins)))
(defthmd s260-root-quiet-pin
 (implies (and (s260-root-quiet-path-p path) (s260-zero-pins-p (s260-root-quiet-pins) pre)) (equal (s260-pin path pre) 0))
 :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (s260-root-quiet-pins)) (sample pre))) :in-theory (enable s260-root-quiet-path-p))))
(defthmd s260-root-quiet-group
 (implies (and (s260-root-quiet-paths-p paths) (s260-zero-pins-p (s260-root-quiet-pins) pre)) (equal (s260-port-values paths pre) (repeat (len paths) 0)))
 :hints (("Goal" :use ((:instance s260-zero-sublist (all (s260-root-quiet-pins)))) :in-theory (enable s260-root-quiet-paths-p))))
(deftheory s260-root-observer-theory
 (union-theories '(s260-root-quiet-pin s260-root-quiet-group (:e s260-root-quiet-path-p) (:e s260-root-quiet-paths-p)) (theory 's260-observer-low-theory)))
(defthmd s260-root-cache-rows
 (implies (and (s260-zero-pins-p (s260-root-quiet-pins) pre) (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
   (equal (s260-kv-half-row bank unit half writep pre post) nil))
 :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
          :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal) (theory 's260-root-observer-theory)))))

(defthmd s260-root-local-reads
 (implies (and (s260-zero-pins-p (s260-root-quiet-pins) pre) (bitp en)
          (equal (s260-port-values (s260-den-enable-pins) pre) (repeat 48 en)))
    (equal (s260-local-bank-rows *s14-model-banks* nil pre post)
       (if (eql en 1) (list (list :den '(:den) (s260-pin-word (s260-core-pin "den_operand" post) 48 t))) nil)))
 :hints (("Goal" :cases ((eql en 1)) :in-theory (union-theories '(s260-local-bank-rows bitp (:e s260-den-enable-pins) binary-append) (theory 's260-root-observer-theory)) :do-not-induct t)))
(defthmd s260-root-local-writes
 (implies (and (s260-zero-pins-p (s260-root-quiet-pins) pre) (member-equal pc '(5 62 93)) (equal (s260-core-pin "pc" pre) pc)
          (bitp (s260-core-pin "store" pre)))
    (equal (s260-local-bank-rows *s14-model-banks* t pre post)
        (if (eql (s260-core-pin "store" pre) 1) (list (list :den '(:den) (s260-pin-word (s260-core-pin "den_q" post) 48 t))) nil)))
 :hints (("Goal" :cases ((eql (s260-core-pin "store" pre) 1) (equal pc 5) (equal pc 62))
   :in-theory (union-theories '(s260-local-bank-rows (:e s260-scalar-write-gate) (:e nth) member-equal bitp (:e natp) binary-append) (theory 's260-root-observer-theory)) :do-not-induct t)))
(defthmd s260-root-rom-and-tape-quiet
 (implies (s260-zero-pins-p (s260-root-quiet-pins) pre)
     (and (not (s260-tape-row t pre post)) (not (s260-tape-row nil pre post)) (not (s260-rom-rows pre post))))
 :hints (("Goal" :in-theory (union-theories '(s260-rom-rows s260-tape-row binary-append) (theory 's260-root-observer-theory)))))

(defthmd s260-square-root-issue-target
 (implies (member-equal pc '(5 62 93)) (equal (s260-source-issue-target pc pre) '(:den)))
 :hints (("Goal" :cases ((equal pc 5) (equal pc 62))
   :in-theory (union-theories '(s260-source-issue-target s260-observed-destinations (:e natp) (:e <) (:e nth) (:e consp)
       (:e assoc-equal) member-equal (:e member-equal) (:e eq) (:e eql) (:e equal) (:e car) (:e cdr) (:e endp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-root-actual-reads-and-writes
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (member-equal pc '(5 62 93)) (integerp age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0)))
    (and (equal (s260-source-access-rows nil pre post) (if (equal age 0) (list (list :den '(:den) (s260-pin-word (s260-core-pin "den_operand" post) 48 t))) nil))
         (equal (s260-source-access-rows t pre post) (if (equal age 127) (list (list :den '(:den) (s260-pin-word (s260-core-pin "den_q" post) 48 t))) nil))
         (not (s260-tape-row t pre post)) (equal (s260-pin "respond" pre) 0) (equal (s260-pin "done" pre) 0) (equal (s260-core-pin "multiply" pre) 0))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal age 0) (equal age 127))
    :use (s260-root-monitor-flags-from-the-clock s260-root-physical-control-and-data-pins
      (:instance s260-root-local-reads (en (if (equal age 0) 1 0)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
      (:instance s260-root-local-writes (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
      (:instance s260-root-rom-and-tape-quiet (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
   :in-theory (union-theories '(s260-copy-pin-lists s260-source-access-rows s260-root-cache-rows s260-root-quiet-pin (:e s260-root-quiet-path-p)
     s260-core-pin (:e bitp) (:e booleanp) (:e member-equal) (:e eql) eql (:e equal)
     binary-append (:e binary-append) endp atom (:e consp) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-first-engine-register-is-busy
 (implies (member-eq engine '(:root :divider)) (equal (car (s260-port-values (s260-engine-all-paths engine) pre)) (s260-engine-pin engine "busy_q" pre)))
 :hints (("Goal" :cases ((eq engine :root)) :in-theory (enable s260-engine-all-paths s260-engine-pin s260-arithmetic-prefix s260-port-values member-equal))))
(defthmd s260-live-unit-busy-on-each-side
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (member-eq engine '(:root :divider))
    (and (equal (s260-engine-pin engine "busy_q" pre) (car (s260-saved-engine engine prior fixed)))
         (equal (s260-engine-pin engine "busy_q" post) (car (s260-saved-engine engine next fixed))))))
 :hints (("Goal" :use ((:instance s260-slow-registers-cross-the-clock (pins (list 1 rx)))
     (:instance s260-first-engine-register-is-busy (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (:instance s260-first-engine-register-is-busy (pre (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
     :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-root-digit-engine-busy
 (equal (car (s14-root-slot-state age rad (s260-zero-unit :root))) (if (and (< 2 age) (<= age 25)) 1 0))
 :hints (("Goal" :in-theory (e/d (s14-root-slot-state s14-root-work s14-root-answer s260-zero-unit) (s14-root-digits)))))
(defthmd s260-physical-root-launch-from-two-busy-samples
 (implies (and (integerp age) (equal (s260-core-pin "op" pre) 11) (equal (s260-core-pin "issue" pre) (if (equal age 2) 1 0))
    (equal (s260-core-pin "multiply" pre) 0) (equal (s260-engine-pin :divider "busy_q" post) 0)
    (equal (s260-engine-pin :root "busy_q" pre) (if (and (< 2 age) (<= age 25)) 1 0))
    (equal (s260-engine-pin :root "busy_q" post) (if (and (< 2 (+ 1 age)) (<= (+ 1 age) 25)) 1 0)))
   (equal (s260-issued-computation pre post) (if (equal age 2) '(:root) nil)))
 :hints (("Goal" :cases ((equal age 2) (< age 2) (<= age 25))
     :in-theory (union-theories '(s260-issued-computation s260-engine-launch s260-engine-pin (:e s260-arithmetic-prefix) (:e binary-append)
       (:e natp) (:e nth) (:e member-equal) (:e equal) (:e eql) (:e binary-+) eql binary-append endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-the-first-root-issues-on-the-actual-busy-transition
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
 (implies (and (bitp rx) (unsigned-byte-p 7 age) (unsigned-byte-p 7 limit) (unsigned-byte-p 45 rad)
       (s260-first-root-state age rad limit prior fixed) (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) 0))
    (equal (s260-issued-computation pre post) (if (equal age 2) '(:root) nil))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-reachable-root-inputs-and-handshake s260-root-age-step-arithmetic
     s260-first-root-takes-the-physical-clock s260-root-digit-engine-busy (:instance s260-root-digit-engine-busy (age (1+ age))) (:instance s260-root-physical-control-and-data-pins (pc 5)) (:instance s260-root-actual-reads-and-writes (pc 5))
     (:instance s260-live-unit-busy-on-each-side (engine :root)) (:instance s260-live-unit-busy-on-each-side (engine :divider))
     (:instance s260-physical-root-launch-from-two-busy-samples (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
  :in-theory (union-theories '(s260-first-root-state s260-root-digit-engine-busy (:e s260-zero-unit) (:e car) (:e member-equal)) (theory 'minimal-theory)))))
(defthmd s260-third-root-digit-field (equal (nth 2 ds) (caddr ds))
 :hints (("Goal" :in-theory (enable nth))))
(defthmd s260-root-return-width
 (implies (unsigned-byte-p 45 rad) (unsigned-byte-p 23 (acl2::tp-value :isqrt (list (list :immediate rad)))))
 :hints (("Goal" :use ((:instance s14-root-invariant-at-every-digit (i 23)) s14-23-digits-equal-the-pilot-reference)
    :in-theory (union-theories '(s260-third-root-digit-field s14-root-invariant (:e natp) (:e <) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-positive-root-register-decodes
 (implies (unsigned-byte-p 45 word) (and (equal (s260-pin-word word 48 t) word)
       (equal (s260-pin-word (s260-signed-bus 48 word) 64 t) word)))
 :hints (("Goal" :use ((:instance s260-rms-word-encodings (v word))
      (:instance s260-normalization-interprets-registered-signed-words (ss word) (a word))
      (:instance acl2::loghead-identity (size 48) (i word)) (:instance acl2::loghead-identity (size 64) (i word)))
      :in-theory (enable unsigned-byte-p signed-byte-p integer-range-p))))
(defthmd s260-reachable-root-typed-return
 (implies (unsigned-byte-p 45 rad) (unsigned-byte-p 45 (acl2::tp-value :isqrt (list (list :immediate rad)))))
 :hints (("Goal" :use (s260-root-return-width) :in-theory (enable unsigned-byte-p integer-range-p))))

(defund s260-root-read-rows (rad) (list (list :den '(:den) rad)))
(defund s260-root-transaction (rad) (list :isqrt (list (list '(:den) rad)) '(:den) (acl2::tp-value :isqrt (list (list :immediate rad)))))
(defund s260-root-effects (age owner rad)
 (cond ((equal age 0) (list (list :read owner '(:den) rad)))
       ((equal age 2) (list (list :issue owner :isqrt (list (list '(:den) rad)) '(:den))))
       ((equal age 127) (list (list :write owner '(:den) (acl2::tp-value :isqrt (list (list :immediate rad)))))) (t nil)))
(defthmd s260-root-observer-numeric-pins
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
 (implies (and (bitp rx) (unsigned-byte-p 7 age) (unsigned-byte-p 7 limit) (unsigned-byte-p 45 rad)
       (s260-first-root-state age rad limit prior fixed) (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) 0))
    (and (implies (equal age 2) (equal (s260-pin-word (s260-core-pin "arg0" pre) 64 t) rad))
         (equal (s260-source-access-rows nil pre post) (if (equal age 0) (s260-root-read-rows rad) nil))
         (equal (s260-source-access-rows t pre post) (if (equal age 127) (s260-root-read-rows (acl2::tp-value :isqrt (list (list :immediate rad)))) nil)))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal age 0) (equal age 2) (equal age 127)) :use (s260-root-age-step-arithmetic
     s260-reachable-root-inputs-and-handshake s260-first-root-storage-advances s260-rms-measured-fields s260-den-operand-across-the-rise s260-reachable-root-typed-return
     (:instance s260-root-physical-control-and-data-pins (pc 5)) (:instance s260-root-actual-reads-and-writes (pc 5)))
     :in-theory (union-theories '(s260-first-root-state s260-root-read-rows s260-positive-root-register-decodes (:e equal) (:e member-equal))
        (theory 'minimal-theory)))))
(defthmd s260-first-root-observed-argument
 (equal (take 1 (s260-port-values (s260-operand-outputs) pre)) (list (s260-core-pin "arg0" pre)))
 :hints (("Goal" :in-theory (enable s260-operand-outputs s260-port-values s260-core-pin s260-pin take))))
(defthmd s260-root-observer-event-and-ownership
 (implies (and (natp age)
        (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0) (equal (s260-pin "busy" pre) 1)
        (equal (s260-pin "done" pre) 0) (equal (s260-core-pin "pc" pre) 5) (equal (s260-core-pin "op" pre) 11) (equal (s260-core-pin "age" pre) age)
        (equal (s260-source-access-rows nil pre post) (if (equal age 0) (s260-root-read-rows rad) nil))
        (equal (s260-source-access-rows t pre post) (if (equal age 127) (s260-root-read-rows (acl2::tp-value :isqrt (list (list :immediate rad)))) nil)) (not (s260-tape-row t pre post))
        (equal (s260-issued-computation pre post) (if (equal age 2) '(:root) nil))
        (implies (equal age 2) (equal (s260-pin-word (s260-core-pin "arg0" pre) 64 t) rad))
        (implies (not (equal age 0)) (equal previous (s260-root-read-rows rad))))
     (equal (s260-observe-source-edge pre post edge (list owner previous))
            (list (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) (s260-root-effects age owner rad))
                  (list owner (s260-root-read-rows rad)))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal age 0) (equal age 2) (equal age 127)) :use ((:instance s260-square-root-issue-target (pc 5)))
     :in-theory (union-theories '(s260-observe-source-edge s260-root-effects s260-root-read-rows s260-first-root-observed-argument
        s260-observed-args s260-issue-events s260-effect-rows s260-reorder-source-reads assoc-equal remove1-equal
        len take nth natp (:e s260-effect-rows) (:e s260-issue-events) (:e remove1-equal) (:e len) (:e unary--) (:e natp) (:e nth) (:e s260-operation-arity)
        (:e member-equal) (:e bitp) (:e not) (:e eq) (:e zp) (:e eql) (:e equal) (:e binary-+) (:e binary-append)
        (:e car) (:e cdr) (:e consp) binary-append endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-the-first-root-slot-observes-one-denominator-fetch-one-engine-launch-and-one-result-write
 (b* ((pins (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior pins fixed)) ((mv record ghost) (s260-observe-source-edge pre post edge (list owner previous))))
 (implies (and (bitp rx) (unsigned-byte-p 7 age) (unsigned-byte-p 7 limit) (unsigned-byte-p 45 rad)
        (s260-first-root-state age rad limit prior fixed) (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) 0)
        (s14-idle-transmitterp (s260-saved-transmitter prior fixed)) (implies (not (equal age 0)) (equal previous (s260-root-read-rows rad))))
   (and (equal record (list '((:uart-tx . 1)) (s260-root-effects age owner rad)))
        (equal ghost (list owner (s260-root-read-rows rad))) (s14-idle-transmitterp (s260-saved-transmitter next fixed)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-reachable-root-inputs-and-handshake s260-root-age-step-arithmetic s260-root-observer-numeric-pins
   s260-the-first-root-issues-on-the-actual-busy-transition s260-released-idle-uart-without-request s260-parked-released-reset-pin
   (:instance s260-root-physical-control-and-data-pins (pc 5)) (:instance s260-root-actual-reads-and-writes (pc 5))
   (:instance s260-root-observer-event-and-ownership (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
  :in-theory (union-theories '(s260-copy-pin-lists unsigned-byte-p integer-range-p natp mv-nth (:e zp) (:e binary-+) car-cons cdr-cons cons-equal
      (:e s260-pin-word) (:e member-equal) (:e equal)) (theory 'minimal-theory)))) :rule-classes nil)
