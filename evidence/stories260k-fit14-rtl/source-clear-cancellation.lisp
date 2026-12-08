(in-package "SV")

(include-book "source-v2-command-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-checked-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defund s260-cancel-pre-paths () (cons "done" *s260-work-enable-paths*))
(defun s260-zero-port-tests (xs)
  (if (endp xs) -1
    (svex-call 'bitand (list (svex-call '=== (list (car xs) 0)) (s260-zero-port-tests (cdr xs))))))
(defund s260-cancel-check-form (xs clear)
  (svex-call '? (list (svex-call '=== (list clear 1)) (s260-zero-port-tests xs) -1)))
(defund s260-cancel-active-form (paths post)
 (let* ((table (s260-instrumented-ports)) (pins '(("clk" . 0) ("rst_n" . 1)))
        (xs (s260-port-rhses paths table))
        (xs (if post (s260-raised-expressions xs (car (s260-machine))) xs))
        (xs (s260-specialize-expressions xs pins))
        (clear (car (s260-specialize-expressions (s260-port-rhses '("clear") table) pins))))
    (svex-rewrite-top (s260-cancel-check-form xs clear))))

(local (value-triple (acl2::tshell-ensure)))

(make-event (s260-lrat-equality-event '*s260-cancel-ports-lrat* (s260-cancel-active-form (s260-cancel-pre-paths) nil) -1))
(make-event (s260-lrat-equality-event '*s260-cancel-engines-lrat* (s260-cancel-active-form (s260-parked-engines) t) -1))

(defun s260-all-zero-words-p (words)
 (if (endp words) t (and (equal (car words) 0) (s260-all-zero-words-p (cdr words)))))
(defthmd s260-case-zero-test
 (implies (4vec-p v) (equal (4vec-=== v 0) (if (equal v 0) -1 0)))
 :hints (("Goal" :in-theory (enable 4vec-=== 2vec 4vec-fix))))
(defthmd s260-zero-port-tests-denote
 (equal (svex-eval (s260-zero-port-tests xs) env)
        (if (s260-all-zero-words-p (svexlist-eval xs env)) -1 0))
 :hints (("Goal" :induct (len xs)
    :expand ((s260-zero-port-tests xs) (svexlist-eval xs env))
    :in-theory (enable s260-zero-port-tests s260-all-zero-words-p svexlist-eval svex-eval svex-apply s260-case-zero-test))))
(defthmd s260-clear-test-denotes
 (implies (equal (svex-eval clear env) 1)
     (equal (svex-eval (s260-cancel-check-form xs clear) env)
            (if (s260-all-zero-words-p (svexlist-eval xs env)) -1 0)))
 :hints (("Goal" :in-theory (enable s260-cancel-check-form svex-eval svex-apply s260-zero-port-tests-denote))))
(defthmd s260-all-zero-observed-pins
 (equal (s260-all-zero-words-p (s260-port-values paths pre)) (s260-zero-pins-p paths pre))
 :hints (("Goal" :induct (len paths) :in-theory (enable s260-all-zero-words-p s260-port-values s260-zero-pins-p s260-pin))))
(defthmd s260-clear-certificates
  (and (s260-checked-equality-p (s260-cancel-active-form (s260-cancel-pre-paths) nil) -1 *s260-cancel-ports-lrat*)
       (s260-checked-equality-p (s260-cancel-active-form (s260-parked-engines) t) -1 *s260-cancel-engines-lrat*))
 :hints (("Goal" :in-theory (union-theories '((:e s260-checked-equality-p) (:e s260-cancel-active-form)
                 (:e s260-cancel-pre-paths) (:e s260-parked-engines)) (theory 'minimal-theory)))))

(defthmd s260-clear-pin-of-snapshot
 (equal (car (s260-port-values '("clear") pre)) (s260-pin "clear" pre))
 :hints (("Goal" :in-theory (enable s260-port-values s260-pin))))
(defthmd s260-cancel-group-membership
 (and (s260-projected-paths-known-p (s260-cancel-pre-paths) (s260-instrumented-ports))
      (s260-projected-paths-known-p (s260-parked-engines) (s260-instrumented-ports))
      (s260-projected-paths-known-p '("clear") (s260-instrumented-ports)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-cancel-pre-paths) (:e s260-parked-engines) (:e s260-instrumented-ports)
                    (:e s260-projected-paths-known-p)) (theory 'minimal-theory)))))
(defthmd s260-specialized-clear-is-observed
 (b* ((env (s260-driving-env prior 0 1 rx fixed)) (table (s260-instrumented-ports))
      (xs (s260-specialize-expressions (s260-port-rhses '("clear") table) '(("clk" . 0) ("rst_n" . 1)))))
    (equal (svex-eval (car xs) env) (s260-pin "clear" (svex-alist-eval table env))))
 :hints (("Goal" :use (s260-cancel-group-membership (:instance s260-driving-released-low-clock (before prior)))
     :in-theory (union-theories '(s260-specialized-expressions-denote s260-first-eval-of-length-one s260-specialization-keeps-list-size
            s260-projected-arity s260-projected-expressions-denote s260-clear-pin-of-snapshot (:e len)) (theory 'minimal-theory)))))
(defthmd s260-evaluate-cancel-check-at-rising-edge
 (b* ((lo (s260-driving-env prior 0 1 rx fixed)) (table (s260-instrumented-ports))
      (next (car (s260-machine))) (hi (s260-driving-env (svex-alist-eval next lo) 1 1 rx fixed))
      (pre (svex-alist-eval table lo)) (post (svex-alist-eval table hi)))
   (implies (and (4vec-p rx) (s260-projected-paths-known-p paths table) (equal (s260-pin "clear" pre) 1)
                 (s260-checked-equality-p (s260-cancel-active-form paths highp) -1 proof))
            (s260-zero-pins-p paths (if highp post pre))))
 :hints (("Goal" :cases (highp) :do-not '(preprocess) :use (
        (:instance s260-lrat-svex-equality (a (s260-cancel-active-form paths highp)) (b -1) (env (s260-driving-env prior 0 1 rx fixed)))
        (:instance s260-driving-released-low-clock (before prior)) s260-specialized-clear-is-observed)
      :in-theory (union-theories '(s260-cancel-active-form svex-rewrite-top-correct s260-clear-test-denotes
                s260-specialized-clear-is-observed s260-specialized-expressions-denote s260-raised-expressions-denote
                s260-projected-expressions-denote s260-all-zero-observed-pins s260-literal-word-evaluates (:e integerp) (:e 4vec-p)
                (:e equal)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-clear-suppresses-every-model-and-tape-enable-and-stops-both-iterative-engines
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
   (implies (and (4vec-p rx) (equal (s260-pin "clear" pre) 1))
     (and (s260-zero-pins-p (s260-cancel-pre-paths) pre) (s260-zero-pins-p (s260-parked-engines) post))))
 :hints (("Goal" :use (s260-clear-certificates s260-cancel-group-membership
           (:instance s260-evaluate-cancel-check-at-rising-edge (paths (s260-cancel-pre-paths)) (highp nil) (proof *s260-cancel-ports-lrat*))
           (:instance s260-evaluate-cancel-check-at-rising-edge (paths (s260-parked-engines)) (highp t) (proof *s260-cancel-engines-lrat*)))
      :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)

(defund s260-cancel-port-p (path) (member-equal path (s260-cancel-pre-paths)))
(defund s260-cancel-ports-p (paths) (subsetp-equal paths (s260-cancel-pre-paths)))
(defthmd s260-disabled-work-port
  (implies (and (s260-cancel-port-p path) (s260-zero-pins-p (s260-cancel-pre-paths) pre))
           (equal (s260-pin path pre) 0))
  :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (s260-cancel-pre-paths)) (sample pre)))
           :in-theory (enable s260-cancel-port-p))))
(defthmd s260-disabled-work-ports
 (implies (and (s260-cancel-ports-p paths) (s260-zero-pins-p (s260-cancel-pre-paths) pre))
          (equal (s260-port-values paths pre) (repeat (len paths) 0)))
 :hints (("Goal" :use ((:instance s260-zero-sublist (all (s260-cancel-pre-paths))))
          :in-theory (enable s260-cancel-ports-p))))
(deftheory s260-no-work-theory
  (union-theories '(s260-disabled-work-port s260-disabled-work-ports (:e s260-cancel-port-p) (:e s260-cancel-ports-p))
                  (theory 's260-observer-low-theory)))
(defthmd s260-disabled-local-ports-have-no-rows
 (implies (s260-zero-pins-p (s260-cancel-pre-paths) pre)
          (and (not (s260-local-bank-rows *s14-model-banks* t pre post)) (not (s260-local-bank-rows *s14-model-banks* nil pre post))))
 :hints (("Goal" :do-not-induct t :in-theory (union-theories '(s260-local-bank-rows s260-quiet-scalar-store (:e nth)) (theory 's260-no-work-theory)))))
(defthmd s260-disabled-kv-ports-have-no-rows
 (implies (and (s260-zero-pins-p (s260-cancel-pre-paths) pre) (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
      (not (s260-kv-half-row bank unit half writep pre post)))
 :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
          :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal) (theory 's260-no-work-theory)))))
(defthmd s260-disabled-tape-and-rom-have-no-rows
 (implies (s260-zero-pins-p (s260-cancel-pre-paths) pre)
    (and (not (s260-tape-row writep pre post)) (not (s260-rom-rows pre post))))
 :hints (("Goal" :cases (writep) :in-theory (union-theories '(s260-tape-row s260-rom-rows) (theory 's260-no-work-theory)))))
(defthmd s260-disabled-memory-ports-have-no-rows
 (implies (and (s260-zero-pins-p (s260-cancel-pre-paths) pre) (booleanp writep))
      (not (s260-source-access-rows writep pre post)))
 :hints (("Goal" :cases (writep) :use (s260-disabled-local-ports-have-no-rows)
     :in-theory (union-theories '(s260-source-access-rows s260-disabled-kv-ports-have-no-rows s260-disabled-tape-and-rom-have-no-rows
          booleanp (:e binary-append) (:e booleanp) (:e bitp) (:e member-equal)) (theory 'minimal-theory)))))
(defthmd s260-stopped-engines-have-no-issue
 (implies (and (s260-zero-pins-p (s260-cancel-pre-paths) pre) (s260-zero-pins-p (s260-parked-engines) post))
      (not (s260-issued-computation pre post)))
 :hints (("Goal" :in-theory (union-theories '(s260-issued-computation s260-engine-launch s260-zero-pins-p
                 (:e s260-parked-engines)) (theory 's260-no-work-theory)))))
(defthmd s260-clear-produces-one-invalidation
 (implies (and (s260-zero-pins-p (s260-cancel-pre-paths) pre) (s260-zero-pins-p (s260-parked-engines) post)
                (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 1))
   (equal (s260-observe-source-edge pre post edge ghost)
          (list (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) (list (list :invalidate edge))) nil)))
 :hints (("Goal" :do-not '(preprocess) :in-theory (union-theories '(s260-observe-source-edge s260-disabled-memory-ports-have-no-rows
                 s260-disabled-tape-and-rom-have-no-rows s260-stopped-engines-have-no-issue s260-reorder-empty (:e s260-effect-rows)
                 (:e s260-issue-events) s260-effect-rows s260-issue-events (:e len) (:e unary--) (:e booleanp)
                 binary-append) (theory 's260-no-work-theory)))))
(defthm stories260k-rtl-every-clear-emits-only-invalidate-and-releases-the-current-step-owner
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-pin "clear" pre) 1))
    (equal (s260-observe-source-edge pre post edge ghost)
           (list (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) (list (list :invalidate edge))) nil))))
 :hints (("Goal" :use (stories260k-rtl-clear-suppresses-every-model-and-tape-enable-and-stops-both-iterative-engines s260-parked-released-reset-pin
           (:instance s260-clear-produces-one-invalidation (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
    :in-theory (union-theories '(s260-bit-pins-are-four-state) (theory 'minimal-theory)))) :rule-classes nil)
