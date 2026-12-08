(in-package "SV")

(include-book "source-controller" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-decode" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-command-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-refinement/cursor-refinement" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s260-advance-fields* (append (take 21 *s14-cursor-inputs*) '("bad_issue" "bad_result")))
(defconst *s260-advance-regs*
  (s14-rhs-list *s14-cursor-fields*
     (s14-regs *s14-cursor-fields* (acons "clk" 1 (s14-delay
        (acons "bad_issue" "bad_issue" (acons "bad_result" "bad_result" *s14-cursor-combination*)))))))
(defconst *s260-running-bindings* '(("busy" . 1) ("fault" . 0) ("rst_n" . 1) ("cancel" . 0) ("bad_issue" . 0) ("bad_result" . 0)))
(defconst *s260-good-status-pins* '(("div_ready" . 1) ("div_valid" . 1) ("div_fault" . 0) ("root_ready" . 1) ("root_valid" . 1) ("root_fault" . 0) ("exp_valid" . 1) ("exp_fault" . 0) ("exp_range" . 0)))
(defconst *s260-ready-controller-bindings* (append *s260-good-status-pins* '(("start" . 0) ("first_pos" . 0) ("last_pos" . 0) ("busy" . 1) ("fault" . 0) ("rst_n" . 1) ("cancel" . 0))))
(defund s260-running-data-fields () '("pc" "age" "ii" "jj" "kk" "ell" "pos" "last_q" "op" "block_first" "block_last" "ni" "nj" "nk"))
(defund s260-good-core-row () (append (take 5 *s14-cursor-observed*) *s260-advance-regs*))
(defund s260-reference-core-row () (append (take 5 *s14-cursor-observed*) *s14-cursor-registers*))

(defund s260-advance-paths () (s260-child-paths '("core") *s260-advance-fields*))
(defund s260-good-row-specialized () (s260-specialize-expressions (s260-good-core-row) *s260-running-bindings*))
(defthm s260-checked-running-row-equations
 (and (s260-projected-successor-okp (s260-cursor-outputs t) (s260-advance-paths) *s260-advance-fields*
       *s260-advance-regs* (cadr (s260-machine)) (car (s260-machine)))
  (s260-projected-circuit-okp (take 5 (s260-cursor-outputs nil)) (s260-advance-paths) *s260-advance-fields*
       (take 5 *s14-cursor-observed*) (cadr (s260-machine)) '(("clk" . 0)))
  (subsetp-equal (svexlist-vars (s260-good-row-specialized)) (svarlist-fix (s260-running-data-fields)))
  (equal (s260-good-row-specialized) (s260-specialize-expressions (s260-reference-core-row) *s260-ready-controller-bindings*))
  (equal (s260-specialize-expressions (nthcdr 5 *s14-cursor-observed*) *s260-ready-controller-bindings*) '(0 0))
  (equal *s14-progress-decode* (s260-decode-equations)))
 :rule-classes nil
 :hints (("Goal" :in-theory (union-theories '((:e s260-projected-successor-okp) (:e s260-projected-circuit-okp) (:e s260-cursor-outputs)
         (:e s260-advance-paths) (:e s260-good-core-row) (:e s260-good-row-specialized) (:e s260-running-data-fields) (:e s260-decode-equations)
         (:e s260-reference-core-row) (:e s260-specialize-expressions) (:e s260-machine) (:e car) (:e cdr) (:e svexlist-vars)
         (:e svarlist-fix) (:e subsetp-equal) (:e nthcdr) (:e take)) (theory 'minimal-theory)))))
(defund s260-source-advance-env (pre)
  (pairlis$ *s260-advance-fields* (s260-port-values (s260-advance-paths) pre)))
(defthmd s260-running-row-from-rtl
 (b* (((mv & pre post) (s260-service-rise prior pins fixed)) (actual (s260-source-advance-env pre)))
   (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
     (equal (append (s260-port-values (take 5 (s260-cursor-outputs nil)) pre)
                    (s260-port-values (s260-cursor-outputs t) post))
            (svexlist-eval (s260-good-core-row) actual))))
 :hints (("Goal" :use (s260-checked-running-row-equations
       (:instance s260-clocked-combinational-ports (outputs (take 5 (s260-cursor-outputs nil))) (inputs (s260-advance-paths)) (locals *s260-advance-fields*)
                       (exprs (take 5 *s14-cursor-observed*)))
       (:instance s260-clocked-register-ports (outputs (s260-cursor-outputs t)) (inputs (s260-advance-paths)) (locals *s260-advance-fields*)
                       (exprs *s260-advance-regs*)))
       :in-theory (union-theories '(s260-source-advance-env s260-good-core-row svexlist-eval-of-append) (theory 'minimal-theory)))))
(defthmd s260-legal-running-rows-match
 (implies (and (s260-binding-agrees-p *s260-running-bindings* actual)
               (s260-binding-agrees-p *s260-ready-controller-bindings* ideal)
               (equal (svex-env-extract (s260-running-data-fields) actual) (svex-env-extract (s260-running-data-fields) ideal)))
      (equal (svexlist-eval (s260-good-core-row) actual) (svexlist-eval (s260-reference-core-row) ideal)))
 :hints (("Goal" :use (s260-checked-running-row-equations
       (:instance s260-specialized-expressions-denote (xs (s260-good-core-row)) (bindings *s260-running-bindings*) (env actual))
       (:instance s260-specialized-expressions-denote (xs (s260-reference-core-row)) (bindings *s260-ready-controller-bindings*) (env ideal))
       (:instance svexlist-eval-extract-var-superset (x (s260-good-row-specialized)) (vars (s260-running-data-fields)) (env actual))
       (:instance svexlist-eval-extract-var-superset (x (s260-good-row-specialized)) (vars (s260-running-data-fields)) (env ideal)))
      :in-theory (union-theories '(s260-good-row-specialized) (theory 'minimal-theory)))))

(defund s260-ideal-advance-env (cursor decode)
 (pairlis$ *s14-cursor-inputs* (append cursor '(1 0 0 0 0) (take 6 decode) '(1 1 0 1 1 0 1 0 0))))
(defund s260-running-sample-p (pre)
 (and (equal (s260-core-pin "busy" pre) 1) (equal (s260-core-pin "fault" pre) 0)
      (equal (s260-core-pin "rst_n" pre) 1) (equal (s260-core-pin "cancel" pre) 0)
      (equal (s260-core-pin "bad_issue" pre) 0) (equal (s260-core-pin "bad_result" pre) 0)))
(defthmd s260-running-sample-agrees-with-the-controller
 (let* ((state0 (s260-port-values (s260-cursor-outputs t) pre))
        (decode (s260-port-values (s260-decode-outputs) pre)) (ideal (s260-ideal-advance-env state0 decode))
        (actual (s260-source-advance-env pre)))
   (implies (s260-running-sample-p pre)
     (and (s260-binding-agrees-p *s260-running-bindings* actual)
          (s260-binding-agrees-p *s260-ready-controller-bindings* ideal)
          (equal (svex-env-extract (s260-running-data-fields) actual) (svex-env-extract (s260-running-data-fields) ideal)))))
 :hints (("Goal" :in-theory (enable s260-running-sample-p s260-source-advance-env s260-ideal-advance-env
            s260-pin s260-core-pin s260-port-values s260-binding-agrees-p s260-running-data-fields svex-env-extract svex-env-fastlookup svex-env-lookup))))
(defthmd s260-service-decode-is-the-progress-decode
 (b* ((pre (mv-nth 1 (s260-service-rise prior pins fixed))) (coordinates (s260-port-values (s260-decode-inputs) pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins))) (equal (s260-port-values (s260-decode-outputs) pre) (s14-progress-decode (car coordinates) (cadr coordinates)))))
 :hints (("Goal" :use (s260-checked-running-row-equations s260-checked-physical-decode
           (:instance s260-clocked-combinational-ports (outputs (s260-decode-outputs)) (inputs (s260-decode-inputs))
                    (locals '("pc" "pos")) (exprs (s260-decode-equations))))
    :in-theory (union-theories '(s14-progress-decode s260-read-decode-inputs pairlis$ (:e car) (:e cdr) (:e endp) (:e atom)
                      car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-decode-ignores-everything-but-pc-and-position
 (let ((coord (s260-port-values (s260-decode-inputs) pre)) (cursor (s260-port-values (s260-cursor-outputs t) pre)))
    (and (equal (car coord) (nth 2 cursor)) (equal (cadr coord) (nth 8 cursor))))
 :hints (("Goal" :in-theory (enable s260-port-values))))
(defthmd s260-progress-row-with-ready-engines
 (let ((env (s260-ideal-advance-env cursor (s14-progress-decode (nth 2 cursor) (nth 8 cursor)))))
   (equal (s14-progress-row cursor 91) (list (svexlist-eval *s14-cursor-observed* env) (svexlist-eval *s14-cursor-registers* env))))
 :hints (("Goal" :in-theory (union-theories '(s14-progress-row s260-ideal-advance-env (:e logbit) return-last) (theory 'minimal-theory)))))
(defthmd s260-eval-fault-free-control-fields
 (implies (s260-binding-agrees-p *s260-ready-controller-bindings* ideal)
      (equal (nthcdr 5 (svexlist-eval *s14-cursor-observed* ideal)) '(0 0)))
 :hints (("Goal" :use (s260-checked-running-row-equations (:instance s260-specialized-expressions-denote (bindings *s260-ready-controller-bindings*)
                     (xs (nthcdr 5 *s14-cursor-observed*)) (env ideal)))
        :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svexlist-eval s260-integer-svex-eval
                 (:e nthcdr) nthcdr (:e zp) (:e binary-+) endp atom (:e consp) (:e integerp) (:e car) (:e cdr) car-cons cdr-cons)
                                  (theory 'minimal-theory)))))
(defthmd s260-progress-first-five-fields
 (equal (svexlist-eval (take 5 *s14-cursor-observed*) env) (take 5 (svexlist-eval *s14-cursor-observed* env)))
 :hints (("Goal" :in-theory (union-theories '(svexlist-eval take (:e take) (:e zp) (:e binary-+) endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-actual-controls-and-successor-as-one-row
 (b* (((mv & pre post) (s260-service-rise prior pins fixed))
      (cursor (s260-port-values (s260-cursor-outputs t) pre)) (row (s14-progress-row cursor 91)))
   (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (s260-running-sample-p pre))
      (and (equal (append (s260-port-values (take 5 (s260-cursor-outputs nil)) pre)
                          (s260-port-values (s260-cursor-outputs t) post))
                  (append (take 5 (car row)) (cadr row)))
           (equal (nthcdr 5 (car row)) '(0 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-running-row-from-rtl s260-service-decode-is-the-progress-decode
        (:instance s260-running-sample-agrees-with-the-controller (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
        (:instance s260-legal-running-rows-match (actual (s260-source-advance-env (mv-nth 1 (s260-service-rise prior pins fixed))))
              (ideal (s260-ideal-advance-env (s260-port-values (s260-cursor-outputs t) (mv-nth 1 (s260-service-rise prior pins fixed)))
                           (s260-port-values (s260-decode-outputs) (mv-nth 1 (s260-service-rise prior pins fixed)))))))
     :in-theory (union-theories '(s260-progress-row-with-ready-engines s260-reference-core-row svexlist-eval-of-append
             s260-progress-first-five-fields s260-eval-fault-free-control-fields s260-decode-ignores-everything-but-pc-and-position
             car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-running-tuple (s)
 (list 1 0 (nth 2 s) (nth 3 s) (nth 4 s) (nth 5 s) (nth 6 s) (nth 7 s) (nth 8 s) (nth 9 s)))
(defthmd s260-measured-cursor-is-a-tuple
  (let ((cursor (s260-port-values (s260-cursor-outputs t) pre)))
    (implies (s260-running-sample-p pre) (equal (s260-running-tuple cursor) cursor)))
  :hints (("Goal" :in-theory (enable s260-running-tuple s260-running-sample-p s260-core-pin s260-pin s260-port-values))))
(defthmd s260-first-five-control-ports
 (equal (s260-port-values (take 5 (s260-cursor-outputs nil)) pre)
      (list (s260-core-pin "live" pre) (s260-core-pin "issue" pre) (s260-core-pin "store" pre)
            (s260-core-pin "tape_read" pre) (s260-core-pin "done" pre)))
 :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin))))
(defthm s260-split-five-measured-controls
 (implies (equal (append (list a b c d e) next) (append (take 5 obs) ref))
   (and (equal next ref) (equal e (nth 4 obs))))
 :rule-classes nil
 :hints (("Goal" :expand ((:free (x) (take 0 x)) (:free (x) (take 1 x)) (:free (x) (take 2 x)) (:free (x) (take 3 x)) (:free (x) (take 4 x)) (:free (x) (take 5 x)) (:free (x) (nth 0 x)) (:free (x) (nth 1 x)) (:free (x) (nth 2 x)) (:free (x) (nth 3 x)) (:free (x) (nth 4 x))) :in-theory (union-theories '(binary-append car-cons cdr-cons cons-equal (:e zp) (:e binary-+) endp atom (:e consp) (:e cdr) (:e car) (:e take) (:e nth)) (theory 'minimal-theory)))))
(defthmd s260-two-clean-fault-signals
 (implies (equal (nthcdr 5 obs) '(0 0)) (and (equal (nth 5 obs) 0) (equal (nth 6 obs) 0)))
 :hints (("Goal" :expand ((:free (x) (nth 0 x)) (:free (x) (nth 1 x)) (:free (x) (nth 2 x)) (:free (x) (nth 3 x)) (:free (x) (nth 4 x)) (:free (x) (nth 5 x)) (:free (x) (nth 6 x)) (:free (x) (nthcdr 0 x)) (:free (x) (nthcdr 1 x)) (:free (x) (nthcdr 2 x)) (:free (x) (nthcdr 3 x)) (:free (x) (nthcdr 4 x)) (:free (x) (nthcdr 5 x)) (:free (x) (nthcdr 6 x))) :in-theory (union-theories '(car-cons cdr-cons (:e zp) (:e binary-+) (:e nth) (:e nthcdr) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-row-control-and-fault-flags
 (b* (((mv & pre post) (s260-service-rise prior pins fixed))
      (cursor (s260-port-values (s260-cursor-outputs t) pre)) (row (s14-progress-row cursor 91)))
   (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (s260-running-sample-p pre))
      (and (equal (s260-port-values (s260-cursor-outputs t) post) (cadr row))
           (equal (s260-core-pin "done" pre) (nth 4 (car row)))
           (equal (nth 5 (car row)) 0) (equal (nth 6 (car row)) 0))))
 :hints (("Goal" :use (s260-actual-controls-and-successor-as-one-row
      (:instance s260-split-five-measured-controls (a (s260-core-pin "live" (mv-nth 1 (s260-service-rise prior pins fixed))))
           (b (s260-core-pin "issue" (mv-nth 1 (s260-service-rise prior pins fixed))))
           (c (s260-core-pin "store" (mv-nth 1 (s260-service-rise prior pins fixed))))
           (d (s260-core-pin "tape_read" (mv-nth 1 (s260-service-rise prior pins fixed))))
           (e (s260-core-pin "done" (mv-nth 1 (s260-service-rise prior pins fixed))))
           (next (s260-port-values (s260-cursor-outputs t) (mv-nth 2 (s260-service-rise prior pins fixed))))
           (obs (car (s14-progress-row (s260-port-values (s260-cursor-outputs t) (mv-nth 1 (s260-service-rise prior pins fixed))) 91)))
           (ref (cadr (s14-progress-row (s260-port-values (s260-cursor-outputs t) (mv-nth 1 (s260-service-rise prior pins fixed))) 91)))))
      :in-theory (union-theories '(s260-first-five-control-ports s260-two-clean-fault-signals) (theory 'minimal-theory)))))
(defthmd s260-domain-contains-typed-counters
 (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit)) (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k) (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)))
 :hints (("Goal" :in-theory (union-theories '(s14-progress-domain car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-cursor-consumes-one-clock
 (let* ((row (s14-progress-row s 91)) (o (car row)) (next (cadr row))
        (old (acl2::m5d-logical-cursor s)) (new (acl2::m5d-logical-cursor next)))
   (implies (and (equal s (s260-running-tuple s)) (s14-progress-domain s) (equal (nth 5 o) 0) (equal (nth 6 o) 0))
     (and (equal new (acl2::m5d-next-program-cursor old)) (equal (acl2::m5d-clock-budget new) (1- (acl2::m5d-clock-budget old)))
          (equal (nth 4 o) (s14-b (equal (car next) 0)))
          (implies (not (equal (nth 4 o) 1)) (s14-progress-domain next)))))
 :hints (("Goal" :do-not '(preprocess) :use (
       (:instance s260-domain-contains-typed-counters (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
       (:instance m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline (status 91) (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
       (:instance s14-no-stall-on-a-nonfaulting-running-clock (status 91) (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
    :in-theory (union-theories '(s260-running-tuple s14-progress-preserved (:e unsigned-byte-p) (:e equal))
                          (theory 'minimal-theory)))))

(defund s260-saved-cursor (prior fixed) (s260-register-view (s260-cursor-outputs t) prior fixed))
(defund s260-compute-edge-permitted-p (pre)
 (and (equal (s260-core-pin "rst_n" pre) 1) (equal (s260-core-pin "cancel" pre) 0)
      (equal (s260-core-pin "bad_issue" pre) 0) (equal (s260-core-pin "bad_result" pre) 0)))
(defthmd s260-carry-source-cursor
  (b* (((mv next pre post) (s260-service-rise prior pins fixed)))
    (and (equal (s260-saved-cursor next fixed) (s260-port-values (s260-cursor-outputs t) post))
         (implies (equal (car pins) 1) (equal (s260-port-values (s260-cursor-outputs t) pre) (s260-saved-cursor prior fixed)))))
 :hints (("Goal" :use ((:instance stories260k-rtl-clock-carries-serial-and-cursor-registers-into-the-following-sample (group :cursor)))
    :in-theory (union-theories '(s260-saved-cursor (:e s260-carried-register-paths) (:e s260-cursor-outputs) (:e member-equal))
                 (theory 'minimal-theory)))))
(defthmd s260-domain-establishes-running-signals
 (implies (and (s14-progress-domain (s260-port-values (s260-cursor-outputs t) pre)) (s260-compute-edge-permitted-p pre))
   (s260-running-sample-p pre))
 :hints (("Goal" :in-theory (union-theories '(s14-progress-domain s260-running-sample-p s260-compute-edge-permitted-p s260-core-pin s260-pin
         (:e s260-cursor-outputs) s260-port-values car-cons cdr-cons (:e car) (:e cdr) (:e consp) endp atom) (theory 'minimal-theory)))))
(defthm stories260k-rtl-running-clock-advances-the-reference-program-cursor-and-remaining-clock-count
 (b* (((mv next pre &) (s260-service-rise prior pins fixed))
      (s (s260-saved-cursor prior fixed)) (new (s260-saved-cursor next fixed))
      (old-c (acl2::m5d-logical-cursor s)) (new-c (acl2::m5d-logical-cursor new)) (done (s260-core-pin "done" pre)))
  (implies (and (equal (car pins) 1) (4vec-p (cadr pins)) (s14-progress-domain s) (s260-compute-edge-permitted-p pre))
    (and (equal new-c (acl2::m5d-next-program-cursor old-c)) (equal (acl2::m5d-clock-budget new-c) (1- (acl2::m5d-clock-budget old-c)))
         (equal done (s14-b (equal (car new) 0))) (implies (not (equal done 1)) (s14-progress-domain new)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-carry-source-cursor s260-row-control-and-fault-flags
      (:instance s260-measured-cursor-is-a-tuple (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
      (:instance s260-domain-establishes-running-signals (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
      (:instance s260-reference-cursor-consumes-one-clock (s (s260-port-values (s260-cursor-outputs t) (mv-nth 1 (s260-service-rise prior pins fixed))))))
     :in-theory (union-theories '((:e 4vec-p)) (theory 'minimal-theory)))) :rule-classes nil)
(defun s260-compute-segment-p (history prior fixed)
 (if (endp history) t
   (b* ((p (car history)) ((mv next pre &) (s260-service-rise prior p fixed)))
    (and (equal (car p) 1) (bitp (cadr p)) (s260-compute-edge-permitted-p pre)
         (or (endp (cdr history)) (not (equal (s260-core-pin "done" pre) 1)))
         (s260-compute-segment-p (cdr history) next fixed)))))
(defun s260-program-after-clocks (n cursor)
 (if (zp n) cursor (s260-program-after-clocks (1- n) (acl2::m5d-next-program-cursor cursor))))
(defthmd s260-cursor-budget-is-integer
 (integerp (acl2::m5d-clock-budget cursor))
 :hints (("Goal" :in-theory (enable acl2::m5d-clock-budget))))
(defthmd s260-empty-compute-prefix
  (implies (endp h) (and (equal (s260-state-after-pins h prior fixed) prior) (equal (len h) 0)))
  :hints (("Goal" :expand ((s260-state-after-pins h prior fixed) (len h)) :in-theory (theory 'minimal-theory))))
(defthmd s260-compute-clock-arithmetic
  (implies (and (integerp a) (natp k))
    (equal (- (1- a) k) (- a (1+ k)))))
(defthmd s260-next-model-clock-on-nonnegative-count
  (implies (natp k)
    (equal (s260-program-after-clocks (+ 1 k) cursor) (s260-program-after-clocks k (acl2::m5d-next-program-cursor cursor))))
  :hints (("Goal" :expand ((s260-program-after-clocks (+ 1 k) cursor)) :in-theory (disable acl2::m5d-next-program-cursor))))
(defthmd s260-empty-model-clock (equal (s260-program-after-clocks 0 cursor) cursor)
   :hints (("Goal" :expand ((s260-program-after-clocks 0 cursor)))))
(defthm stories260k-rtl-uninterrupted-compute-prefix-follows-the-reference-schedule
 (let* ((initial (s260-saved-cursor prior fixed)) (final (s260-saved-cursor (s260-state-after-pins history prior fixed) fixed))
        (start (acl2::m5d-logical-cursor initial)) (finish (acl2::m5d-logical-cursor final)))
   (implies (and (s14-progress-domain initial) (s260-compute-segment-p history prior fixed))
    (and (equal finish (s260-program-after-clocks (len history) start))
         (equal (acl2::m5d-clock-budget finish) (- (acl2::m5d-clock-budget start) (len history))))))
 :hints (("Goal" :induct (s260-compute-segment-p history prior fixed)
    :in-theory (union-theories '(s260-compute-segment-p s260-state-after-pins s260-same-service-state len endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((endp (cdr history)))
    :use ((:instance stories260k-rtl-running-clock-advances-the-reference-program-cursor-and-remaining-clock-count (pins (car history))))
    :expand ((s260-compute-segment-p history prior fixed) (s260-state-after-pins history prior fixed)
             (len history) (:free (n c) (s260-program-after-clocks (+ 1 n) c)))
    :in-theory (union-theories '(s260-same-service-state s260-bit-pins-are-four-state s260-cursor-budget-is-integer
             s260-compute-clock-arithmetic s260-next-model-clock-on-nonnegative-count s260-empty-compute-prefix s260-empty-model-clock
             (:e binary-+) (:e unary--) (:type-prescription len) (:type-prescription acl2::m5d-clock-budget) (:e zp)
             endp atom natp car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((s260-state-after-pins history prior fixed) (len history))
    :in-theory (union-theories '(s260-empty-model-clock s260-cursor-budget-is-integer (:type-prescription acl2::m5d-clock-budget) s260-compute-clock-arithmetic endp atom (:e zp) acl2::fold-consts-in-+ unicity-of-0
                      fix (:e unary--)) (theory 'minimal-theory))))
 :rule-classes nil)
