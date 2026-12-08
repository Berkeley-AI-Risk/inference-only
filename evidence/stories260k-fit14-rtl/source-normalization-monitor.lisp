(in-package "SV")

(include-book "source-normalization-wires" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-observation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-rms-enable-pins () (s260-scalar-fetch-ports 48 "ss_operand_bit"))
(defund s260-rms-quiet-pins ()
 (cons "respond" (set-difference-equal (s260-cancel-pre-paths)
    (append '(("core" . "issue") ("core" . "store") ("core" . "multiply") ("core" . "ss_fetch") ("core" . "x_re"))
            (s260-rms-enable-pins)))))
(defund s260-rms-monitor-pins ()
 (append (s260-rms-quiet-pins) (s260-rms-enable-pins) '(("core" . "multiply"))))
(defund s260-rms-monitor-values (pc fetch)
 (append (repeat (len (s260-rms-quiet-pins)) 0) (repeat 48 fetch) (list (if (eq (s260-rms-kind pc) :clear) 0 1) 0 0)))
(defund s260-rms-monitor-form (pc)
 (let ((fetch (car (s260-copy-observables '(("core" . "ss_fetch")) nil))))
  (svex-rewrite-top (s260-transfer-claim (s260-copy-observables (s260-copy-quiet-controls) nil) (list 1 0 pc 0 0 0)
     (s260-copy-observables (s260-rms-monitor-pins) (s260-parked-engines)) (s260-rms-monitor-values pc fetch)))))
(defun s260-rms-monitor-events (sites)
 (if (endp sites) nil
  (let* ((pc (car sites)) (cert (acl2::packn-pos (list '*s260-norm-monitor- pc '*) 's260-rms-monitor-events))
         (name (acl2::packn-pos (list 's260-norm-monitor- pc) 's260-rms-monitor-events)))
   (list* `(local (make-event (s260-lrat-equality-event ',cert (s260-rms-monitor-form ,pc) -1)))
       `(local (defthmd ,name (equal (svex-eval (s260-rms-monitor-form ,pc) env) -1)
          :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-rms-monitor-form ,pc)) (b -1) (proof ,cert)))
             :in-theory (union-theories '((:e s260-rms-monitor-form) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory))))))
       (s260-rms-monitor-events (cdr sites))))))
(make-event (cons 'progn (s260-rms-monitor-events *s260-rms-sites*)))
(defthmd s260-rms-monitor-checked
 (implies (member-equal pc *s260-rms-sites*) (equal (svex-eval (s260-rms-monitor-form pc) env) -1))
 :hints (("Goal" :use (s260-norm-monitor-2 s260-norm-monitor-3 s260-norm-monitor-4 s260-norm-monitor-59 s260-norm-monitor-60 s260-norm-monitor-61 s260-norm-monitor-90 s260-norm-monitor-91 s260-norm-monitor-92) :in-theory (union-theories '(member-equal endp atom (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)))))

(defthmd s260-rms-monitor-paths-checked
 (and (s260-projected-paths-known-p (s260-rms-monitor-pins) (s260-instrumented-ports))
      (s260-projected-paths-known-p '(("core" . "ss_fetch")) (s260-instrumented-ports))
      (equal (len (s260-rms-enable-pins)) 48) (equal (len (s260-copy-observables '(("core" . "ss_fetch")) nil)) 1))
 :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-projected-paths-known-p) (:e s260-copy-observables)
     (:e s260-rms-monitor-pins) (:e s260-rms-enable-pins) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-rms-monitor-samples
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (lo (s260-driving-env prior 0 1 rx fixed)))
  (implies (bitp rx)
   (and (equal (svex-eval (car (s260-copy-observables '(("core" . "ss_fetch")) nil)) lo) (s260-core-pin "ss_fetch" pre))
        (equal (svexlist-eval (s260-copy-observables (s260-rms-monitor-pins) (s260-parked-engines)) lo)
               (append (s260-port-values (s260-rms-monitor-pins) pre) (s260-port-values (s260-parked-engines) post))))))
 :hints (("Goal" :use (s260-rms-monitor-paths-checked s260-copy-quiet-port-tables
       (:instance s260-edge-contact-exprs-denote (low (s260-rms-monitor-pins)) (high (s260-parked-engines)))
       (:instance s260-edge-contact-exprs-denote (low '(("core" . "ss_fetch"))) (high nil))
       (:instance s260-first-eval-of-length-one (xs (s260-copy-observables '(("core" . "ss_fetch")) nil)) (env (s260-driving-env prior 0 1 rx fixed))))
    :in-theory (union-theories '(s260-copy-observables s260-core-pin s260-port-values s260-pin binary-append endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-evaluate-same-contact-forty-eight-times
 (equal (svexlist-eval (repeat 48 x) env) (repeat 48 (svex-eval x env)))
 :hints (("Goal" :use ((:instance s260-evaluate-repeated-contact (n 48))) :in-theory (theory 'minimal-theory))))
(defthmd s260-evaluate-rms-monitor
 (equal (svexlist-eval (s260-rms-monitor-values pc fetch) env) (s260-rms-monitor-values pc (svex-eval fetch env)))
 :hints (("Goal" :cases ((eq (s260-rms-kind pc) :clear)) :in-theory (union-theories '(s260-rms-monitor-values eql eq (:e equal) svexlist-eval-of-append s260-evaluate-same-contact-forty-eight-times
      s260-evaluate-list-of-integers (:e integer-listp) (:e s260-rms-quiet-pins) (:e len) (:e repeat)) (theory 'minimal-theory)))))
(defthmd s260-quiet-rms-integer-guard
 (implies (member-equal pc *s260-rms-sites*) (integer-listp (list 1 0 pc 0 0 0)))
 :hints (("Goal" :in-theory (enable member-equal))))
(defthmd s260-rms-observed-enables
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (member-equal pc *s260-rms-sites*) (bitp rx) (equal (s260-port-values (s260-copy-quiet-controls) pre) (list 1 0 pc 0 0 0)))
    (equal (append (s260-port-values (s260-rms-monitor-pins) pre) (s260-port-values (s260-parked-engines) post))
       (s260-rms-monitor-values pc (s260-core-pin "ss_fetch" pre)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-rms-monitor-samples s260-copy-quiet-sampled-expressions s260-quiet-rms-integer-guard
      (:instance s260-rms-monitor-checked (env (s260-driving-env prior 0 1 rx fixed)))
      (:instance s260-transfer-claim-denotes (contacts (s260-copy-observables (s260-copy-quiet-controls) nil)) (words (list 1 0 pc 0 0 0))
        (xs (s260-copy-observables (s260-rms-monitor-pins) (s260-parked-engines))) (ys (s260-rms-monitor-values pc (car (s260-copy-observables '(("core" . "ss_fetch")) nil)))) (env (s260-driving-env prior 0 1 rx fixed))))
    :in-theory (union-theories '(s260-rms-monitor-form svex-rewrite-top-correct s260-evaluate-rms-monitor (:e integer-listp)) (theory 'minimal-theory)))))

(defthmd s260-rms-named-fields
 (and (equal (s260-port-values '(("core" . "multiply")) pre) (list (s260-core-pin "multiply" pre)))
     (equal (s260-port-values (s260-rms-monitor-pins) pre)
        (append (s260-port-values (s260-rms-quiet-pins) pre) (s260-port-values (s260-rms-enable-pins) pre) (list (s260-core-pin "multiply" pre)))))
 :hints (("Goal" :in-theory (union-theories '(s260-rms-monitor-pins s260-port-values-append s260-port-values s260-core-pin s260-pin endp atom (:e consp)
     (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-rms-extra-bits
 (implies (equal (append (s260-port-values (s260-rms-monitor-pins) pre) (s260-port-values (s260-parked-engines) post))
                (s260-rms-monitor-values pc fetch))
     (and (s260-zero-pins-p (s260-rms-quiet-pins) pre)
          (equal (s260-port-values (s260-rms-enable-pins) pre) (repeat 48 fetch))
          (equal (s260-core-pin "multiply" pre) (if (eq (s260-rms-kind pc) :clear) 0 1)) (equal (s260-port-values (s260-parked-engines) post) '(0 0))))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq (s260-rms-kind pc) :clear)) :use (
  (:instance s260-zero-words-imply-quiet (paths (s260-rms-quiet-pins)) (sample pre))
  (:instance s260-rms-monitor-paths-checked)
  (:instance s260-split-port-groups (a (s260-port-values (s260-rms-quiet-pins) pre)) (b (repeat (len (s260-rms-quiet-pins)) 0))
    (tail (append (s260-port-values (s260-rms-enable-pins) pre) (cons (s260-core-pin "multiply" pre) (s260-port-values (s260-parked-engines) post))))
    (rest (append (repeat 48 fetch) (list (if (eq (s260-rms-kind pc) :clear) 0 1) 0 0))))
  (:instance s260-split-port-groups (a (s260-port-values (s260-rms-enable-pins) pre)) (b (repeat 48 fetch))
    (tail (cons (s260-core-pin "multiply" pre) (s260-port-values (s260-parked-engines) post))) (rest (list (if (eq (s260-rms-kind pc) :clear) 0 1) 0 0))))
    :in-theory (union-theories '(s260-rms-named-fields s260-rms-monitor-values s260-port-words-shape s260-repeated-words-shape
        acl2::associativity-of-append binary-append nfix natp (:type-prescription len) (:e consp) (:e nfix) cons-equal endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-rms-quiet-path-p (path) (member-equal path (s260-rms-quiet-pins)))
(defund s260-rms-quiet-paths-p (paths) (subsetp-equal paths (s260-rms-quiet-pins)))
(defthmd s260-rms-quiet-pin
 (implies (and (s260-rms-quiet-path-p path) (s260-zero-pins-p (s260-rms-quiet-pins) pre)) (equal (s260-pin path pre) 0))
 :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (s260-rms-quiet-pins)) (sample pre))) :in-theory (enable s260-rms-quiet-path-p))))
(defthmd s260-rms-quiet-group
 (implies (and (s260-rms-quiet-paths-p paths) (s260-zero-pins-p (s260-rms-quiet-pins) pre)) (equal (s260-port-values paths pre) (repeat (len paths) 0)))
 :hints (("Goal" :use ((:instance s260-zero-sublist (all (s260-rms-quiet-pins)))) :in-theory (enable s260-rms-quiet-paths-p))))
(deftheory s260-rms-observer-theory
 (union-theories '(s260-rms-quiet-pin s260-rms-quiet-group (:e s260-rms-quiet-path-p) (:e s260-rms-quiet-paths-p)) (theory 's260-observer-low-theory)))
(defthmd s260-rms-cache-rows
 (implies (and (s260-zero-pins-p (s260-rms-quiet-pins) pre) (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
   (equal (s260-kv-half-row bank unit half writep pre post) nil))
 :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
          :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal) (theory 's260-rms-observer-theory)))))
(defthmd s260-forty-eight-sum-bits-agree
 (implies (bitp en) (equal (s260-common-enable (repeat 48 en)) en))
 :hints (("Goal" :cases ((equal en 1)) :in-theory (union-theories '(bitp (:e s260-common-enable) (:e repeat)) (theory 'minimal-theory)))))

(defund s260-sum-scratch-reads (ss-en x-en ss addr x)
 (append (if (eql ss-en 1) (list (list :ss '(:ss) ss)) nil)
         (if (eql x-en 1) (list (list :x addr x)) nil)))
(defthmd s260-rms-local-reads
 (implies (and (s260-zero-pins-p (s260-rms-quiet-pins) pre) (bitp en) (bitp (s260-core-pin "x_re" pre))
          (equal (s260-port-values (s260-rms-enable-pins) pre) (repeat 48 en)))
    (equal (s260-local-bank-rows *s14-model-banks* nil pre post)
       (s260-sum-scratch-reads en (s260-core-pin "x_re" pre) (s260-pin-word (s260-core-pin "ss_operand" post) 48 t)
                 (s260-address-from-pins :x (s260-core-pin "x_ra" pre)) (s260-pin-word (s260-core-pin "x_q" post) 16 t))))
 :hints (("Goal" :cases ((eql (s260-core-pin "x_re" pre) 1) (eql en 1))
    :in-theory (union-theories '(s260-local-bank-rows s260-sum-scratch-reads bitp (:e s260-rms-enable-pins) binary-append) (theory 's260-rms-observer-theory)) :do-not-induct t)))
(defund s260-rms-dest (pc) (if (eq (s260-rms-kind pc) :bias) :den :ss))
(defund s260-rms-destination-word (pc post)
 (s260-pin-word (s260-core-pin (if (eq (s260-rms-dest pc) :den) "den_q" "ss_q") post) 48 t))
(defthmd s260-rms-local-writes
 (implies (and (s260-zero-pins-p (s260-rms-quiet-pins) pre) (member-equal pc *s260-rms-sites*) (equal (s260-core-pin "pc" pre) pc)
          (bitp (s260-core-pin "store" pre)))
    (equal (s260-local-bank-rows *s14-model-banks* t pre post)
        (if (eql (s260-core-pin "store" pre) 1) (list (list (s260-rms-dest pc) (list (s260-rms-dest pc)) (s260-rms-destination-word pc post))) nil)))
 :hints (("Goal" :cases ((eql (s260-core-pin "store" pre) 1) (equal pc 2) (equal pc 3) (equal pc 4) (equal pc 59) (equal pc 60) (equal pc 61) (equal pc 90) (equal pc 91) (equal pc 92))
   :in-theory (union-theories '(s260-local-bank-rows (:e s260-scalar-write-gate) (:e nth) s260-rms-destination-word (:e s260-rms-dest)
     member-equal bitp (:e natp) binary-append) (theory 's260-rms-observer-theory)) :do-not-induct t)))
(defthmd s260-rms-rom-and-tape-quiet
 (implies (s260-zero-pins-p (s260-rms-quiet-pins) pre)
     (and (not (s260-tape-row t pre post)) (not (s260-tape-row nil pre post)) (not (s260-rom-rows pre post))))
 :hints (("Goal" :in-theory (union-theories '(s260-rom-rows s260-tape-row binary-append) (theory 's260-rms-observer-theory)))))
(defthmd s260-rms-physical-target
 (implies (member-equal pc *s260-rms-sites*) (equal (s260-source-issue-target pc pre) (list (s260-rms-dest pc))))
 :hints (("Goal" :cases ((equal pc 2) (equal pc 3) (equal pc 4) (equal pc 59) (equal pc 60) (equal pc 61) (equal pc 90) (equal pc 91) (equal pc 92)) :in-theory (union-theories '(s260-source-issue-target s260-observed-destinations (:e s260-rms-dest) (:e natp) (:e <) (:e nth) (:e consp)
       (:e assoc-equal) member-equal (:e member-equal) (:e eq) (:e eql) (:e equal) (:e car) (:e cdr) (:e endp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-sum-fetch-p (pc age) (if (and (not (eq (s260-rms-kind pc) :clear)) (equal age 0)) 1 0))
(defund s260-square-fetch-p (pc age) (if (and (eq (s260-rms-kind pc) :square) (equal age 0)) 1 0))
(defund s260-rms-op (pc) (if (eq (s260-rms-kind pc) :clear) 0 6))
(defthmd s260-rms-observation-signal-values
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc *s260-rms-sites*) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0)))
    (and (equal (s260-core-pin "op" pre) (s260-rms-op pc)) (equal (s260-core-pin "use_w10" pre) 0)
         (equal (s260-core-pin "issue" pre) (if (equal age 2) 1 0)) (equal (s260-core-pin "store" pre) (if (equal age 7) 1 0))
         (equal (s260-core-pin "ss_fetch" pre) (s260-sum-fetch-p pc age))
         (equal (s260-core-pin "x_re" pre) (s260-square-fetch-p pc age)))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-all-three-normalizations-select-the-square-and-bias-operands-and-update-sum-and-denominator)
   :in-theory (union-theories '(s260-rms-port-lists s260-rms-transfer-values s260-rms-op s260-sum-fetch-p s260-square-fetch-p eq eql
     cons-equal binary-append endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-rms-edge-guard
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc *s260-rms-sites*) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
             (equal (s260-port-values (s260-parked-engines) pre) '(0 0)))
    (and (s260-zero-pins-p (s260-rms-quiet-pins) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0))
         (equal (s260-pin "respond" pre) 0) (equal (s260-pin "done" pre) 0)
         (equal (s260-core-pin "multiply" pre) (if (eq (s260-rms-kind pc) :clear) 0 1))
         (equal (s260-port-values (s260-rms-enable-pins) pre) (repeat 48 (s260-sum-fetch-p pc age))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-rms-observed-enables s260-rms-observation-signal-values
       (:instance s260-rms-extra-bits (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))) (fetch (s260-core-pin "ss_fetch" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
       (:instance s260-rms-quiet-pin (path "respond") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (:instance s260-rms-quiet-pin (path "done") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
   :in-theory (union-theories '(s260-copy-guard-values s260-copy-pin-lists (:e s260-rms-quiet-path-p) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-rms-issued-engine
 (implies (and (equal (s260-port-values (s260-parked-engines) post) '(0 0))
               (equal (s260-core-pin "op" pre) (s260-rms-op pc))
               (equal (s260-core-pin "multiply" pre) (if (eq (s260-rms-kind pc) :clear) 0 1))
               (equal (s260-core-pin "use_w10" pre) 0) (bitp (s260-core-pin "issue" pre)))
    (equal (s260-issued-computation pre post) (if (eql (s260-core-pin "issue" pre) 1)
             (if (eq (s260-rms-kind pc) :clear) '(:fast) '(:general)) nil)))
 :hints (("Goal" :cases ((eq (s260-rms-kind pc) :clear) (eql (s260-core-pin "issue" pre) 1)) :use (s260-parked-engine-end-signals)
   :in-theory (union-theories '(s260-issued-computation s260-rms-op s260-engine-launch bitp (:e eq) (:e natp) (:e nth) (:e member-equal)) (theory 's260-rms-observer-theory)))))
(defund s260-rms-observed-reads (pc age pre post)
 (s260-sum-scratch-reads (s260-sum-fetch-p pc age) (s260-square-fetch-p pc age)
      (s260-pin-word (s260-core-pin "ss_operand" post) 48 t) (s260-address-from-pins :x (s260-core-pin "x_ra" pre))
      (s260-pin-word (s260-core-pin "x_q" post) 16 t)))
(defund s260-rms-observed-writes (pc age post)
 (if (equal age 7) (list (list (s260-rms-dest pc) (list (s260-rms-dest pc)) (s260-rms-destination-word pc post))) nil))
(defthmd s260-rms-fetch-bits-are-binary
 (and (bitp (s260-sum-fetch-p pc age)) (bitp (s260-square-fetch-p pc age)))
 :hints (("Goal" :in-theory (enable s260-sum-fetch-p s260-square-fetch-p))))
(defthm stories260k-rtl-only-the-selected-sum-and-scratch-reads-issue-and-destination-write-are-observed-during-normalization
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc *s260-rms-sites*) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
             (equal (s260-port-values (s260-parked-engines) pre) '(0 0)))
    (and (equal (s260-source-access-rows nil pre post) (s260-rms-observed-reads pc age pre post))
         (equal (s260-source-access-rows t pre post) (s260-rms-observed-writes pc age post)) (not (s260-tape-row t pre post))
         (equal (s260-issued-computation pre post) (if (equal age 2) (if (eq (s260-rms-kind pc) :clear) '(:fast) '(:general)) nil))
         (equal (s260-source-issue-target pc pre) (list (s260-rms-dest pc))) (equal (s260-port-values (s260-parked-engines) post) '(0 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-rms-observation-signal-values s260-rms-edge-guard s260-rms-fetch-bits-are-binary
     (:instance s260-rms-local-reads (en (s260-sum-fetch-p pc age)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (:instance s260-rms-local-writes (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (:instance s260-rms-rom-and-tape-quiet (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (:instance s260-rms-issued-engine (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (:instance s260-rms-physical-target (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
   :in-theory (union-theories '(s260-copy-pin-lists s260-rms-observed-reads s260-rms-observed-writes s260-source-access-rows s260-rms-cache-rows
      (:e bitp) (:e booleanp) (:e member-equal) (:e eql) eql (:e equal)
      (:type-prescription s260-sum-scratch-reads) s260-sum-scratch-reads binary-append (:e binary-append) endp atom (:e consp) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
