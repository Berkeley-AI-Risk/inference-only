(in-package "SV")

(include-book "source-first-step-fetch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defconst *s260-launch-controls* '(("busy" . 0) ("fault" . 0) ("rst_n" . 1) ("cancel" . 0) ("start" . 1) ("bad_issue" . 0) ("bad_result" . 0)))
(defconst *s260-launch-constants* (s260-child-paths '("core") '("busy" "fault" "rst_n" "bad_issue" "bad_result" "first_pos")))
(defconst *s260-launch-service-pins* (s260-child-paths '("core") '("cancel" "start" "last_pos")))
(defconst *s260-launch-wires* '("c" "s" (concat 7 (b- (concat 8 "n" 0) 1) 0)))
(defthmd s260-checked-source-launch-pins
 (and (equal (s260-specialize-expressions *s260-advance-regs* *s260-launch-controls*)
             '(1 0 0 0 0 0 0 0 (concat 7 "first_pos" 0) (concat 7 "last_pos" 0)))
      (s260-exact-integer-ports-p *s260-launch-constants* (s260-instrumented-ports) (s260-before-fetch-inputs) '(0 0 1 0 0 0))
      (s260-projected-circuit-okp *s260-launch-service-pins* '("clear" "start" "length") '("c" "s" "n") *s260-launch-wires*
              (s260-instrumented-ports) '(("clk" . 0))))
 :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e s260-exact-integer-ports-p) (:e s260-before-fetch-inputs)
                       (:e s260-instrumented-ports) (:e s260-projected-circuit-okp)) (theory 'minimal-theory)))))
(defthmd s260-launch-wires-for-first-and-last-position
 (implies (and (posp n) (<= n 128))
     (equal (svexlist-eval *s260-launch-wires* (pairlis$ '("c" "s" "n") (list 0 1 n))) (list 0 1 (1- n))))
 :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-apply svex-env-lookup 4vec-concat 4vec-minus
                4vec->upper 4vec->lower 4vec 2vec-p 2vec->val 2vec posp unsigned-byte-p integer-range-p))))
(defthmd s260-launch-source-length-and-actions
 (equal (s260-port-values '("clear" "start" "length") pre)
        (list (s260-pin "clear" pre) (s260-pin "start" pre) (s260-pin "length" pre)))
 :hints (("Goal" :in-theory (enable s260-pin s260-port-values))))
(defthmd s260-accepted-launch-inputs
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)) (n (len (acl2::tp-get :tape s))))
  (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (s260-binding-agrees-p (s260-before-fetch-zeros) prior)
                (eql (nth 1 (s260-nonrunning-actions s)) 1))
    (and (equal (s260-port-values *s260-launch-constants* pre) '(0 0 1 0 0 0))
         (equal (s260-port-values *s260-launch-service-pins* pre) (list 0 1 (1- n))))))
 :hints (("Goal" :do-not '(preprocess)
   :use (s260-checked-source-launch-pins s260-first-cursor-checked s260-parked-sample-bindings s260-nonrunning-facts-at-launch s260-parked-physical-command
         (:instance s260-internal-bindings-see-prior (bits (s260-before-fetch-zeros)) (level 0) (rst 1))
         (:instance s260-exact-integer-ports-denote (paths *s260-launch-constants*) (table (s260-instrumented-ports))
                 (bindings (s260-before-fetch-inputs)) (words '(0 0 1 0 0 0)) (env (s260-driving-env prior 0 1 rx fixed)))
         (:instance s260-instrumented-combinational-ports (outputs *s260-launch-service-pins*) (inputs '("clear" "start" "length"))
                (locals '("c" "s" "n")) (exprs *s260-launch-wires*) (pins (list 1 rx)))
         (:instance s260-launch-wires-for-first-and-last-position (n (len (acl2::tp-get :tape s)))))
   :in-theory (union-theories '(s260-instrumented-rise s260-before-fetch-inputs s260-command-invariant s260-identity-bindings-append
        s260-launch-source-length-and-actions posp (:type-prescription len) mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-measured-launch-env
 (implies (and (equal (s260-port-values *s260-launch-constants* pre) '(0 0 1 0 0 0))
               (equal (s260-port-values *s260-launch-service-pins* pre) (list 0 1 limit)) (integerp limit))
  (let ((env (s260-source-advance-env pre)))
    (and (s260-binding-agrees-p *s260-launch-controls* env)
         (equal (svex-env-lookup "first_pos" env) 0) (equal (svex-env-lookup "last_pos" env) limit))))
 :hints (("Goal" :in-theory (enable s260-source-advance-env s260-port-values s260-binding-agrees-p svex-env-lookup))))
(defthmd s260-values-of-launch-registers
 (implies (and (equal (svex-env-lookup "first_pos" env) 0)
          (unsigned-byte-p 7 (svex-env-lookup "last_pos" env)))
     (equal (svexlist-eval '(1 0 0 0 0 0 0 0 (concat 7 "first_pos" 0) (concat 7 "last_pos" 0)) env) (list 1 0 0 0 0 0 0 0 0 (svex-env-lookup "last_pos" env))))
 :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-apply 4vec-concat 4vec->upper 4vec->lower
      2vec-p 2vec->val unsigned-byte-p integer-range-p))))
(defthmd s260-launch-register-function
 (implies (and (s260-binding-agrees-p *s260-launch-controls* env) (equal (svex-env-lookup "first_pos" env) 0)
          (unsigned-byte-p 7 (svex-env-lookup "last_pos" env)))
     (equal (svexlist-eval *s260-advance-regs* env) (list 1 0 0 0 0 0 0 0 0 (svex-env-lookup "last_pos" env))))
 :hints (("Goal" :use (s260-checked-source-launch-pins
        (:instance s260-specialized-expressions-denote (xs *s260-advance-regs*) (bindings *s260-launch-controls*)))
    :in-theory (union-theories '(s260-values-of-launch-registers) (theory 'minimal-theory)))))
(defthmd s260-service-launch-cursor-equation
 (b* (((mv & pre post) (s260-service-rise prior pins fixed)))
   (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
      (equal (s260-port-values (s260-cursor-outputs t) post) (svexlist-eval *s260-advance-regs* (s260-source-advance-env pre)))))
 :hints (("Goal" :use (s260-checked-running-row-equations
       (:instance s260-clocked-register-ports (outputs (s260-cursor-outputs t)) (inputs (s260-advance-paths)) (locals *s260-advance-fields*)
                       (exprs *s260-advance-regs*)))
       :in-theory (union-theories '(s260-source-advance-env) (theory 'minimal-theory)))))
(defthmd s260-last-position-width
  (implies (and (posp n) (<= n 128)) (and (natp (1- n)) (integerp (1- n)) (unsigned-byte-p 7 (1- n))))
  :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p))))
(defthmd s260-first-launch-loads-complete-cursor
 (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed)) (n (len (acl2::tp-get :tape s))))
   (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (s260-binding-agrees-p (s260-before-fetch-zeros) prior)
                (eql (nth 1 (s260-nonrunning-actions s)) 1))
    (equal (s260-saved-cursor next fixed) (list 1 0 0 0 0 0 0 0 0 (1- n)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-accepted-launch-inputs s260-nonrunning-facts-at-launch
     (:instance s260-carry-source-cursor (pins (list 1 rx))) (:instance s260-service-launch-cursor-equation (pins (list 1 rx)))
     (:instance s260-original-groups-on-both-edges (pins (list 1 rx)) (paths *s260-launch-constants*))
     (:instance s260-original-groups-on-both-edges (pins (list 1 rx)) (paths *s260-launch-service-pins*))
     (:instance s260-measured-launch-env (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (limit (1- (len (acl2::tp-get :tape s)))))
     (:instance s260-launch-register-function (env (s260-source-advance-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
     (:instance s260-last-position-width (n (len (acl2::tp-get :tape s)))))
   :in-theory (union-theories '(s260-same-service-state s260-command-invariant posp (:type-prescription len) s260-bit-pins-are-four-state
            (:e 4vec-p) (:e s260-projected-paths-known-p) (:e s260-machine) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-reference-coordinate (s) (list (acl2::tp-get :plan s) (nfix (acl2::tp-get :index s)) (nfix (acl2::tp-get :age s))))
(defthmd s260-no-cache-before-launch-from-reference
 (b* ((a (s260-nonrunning-actions s)) ((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
   (implies (and (not (acl2::tp-get :plan s)) (not (acl2::tp-get :cached s)) (eql (nth 1 a) 0)
                 (s260-legal-frame-kind (s260-nonrunning-frame s)))
     (and (not (acl2::tp-get :cached next)) (not (acl2::tp-get :plan next)))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-tape-after-command s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-nonrunning-effects s260-nonrunning-reply s260-command-next-length
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))
(defthmd s260-launched-reference-plan
 (b* ((a (s260-nonrunning-actions s)) (n (len (acl2::tp-get :tape s))) ((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
   (implies (and (not (acl2::tp-get :plan s)) (not (acl2::tp-get :cached s)) (eql (nth 1 a) 1))
     (and (equal (s260-reference-coordinate next) (list (acl2::tp-plan 0 n) 0 0))
          (equal (acl2::tp-get :owner next) edge) (not effects) (not commit))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-reference-coordinate nfix (:e nfix) (:e integerp) (:e <) (:e unary--) commutativity-of-+ unicity-of-0 fix (:type-prescription len) s260-tape-after-command s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-nonrunning-effects s260-nonrunning-reply s260-command-next-length
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))
(defthmd s260-cache-before-launch-on-binary-pins
 (b* ((a (s260-nonrunning-actions s)) ((mv next & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p)) (s260-command-invariant prior fixed s g)
             (not (acl2::tp-get :cached s)) (or (not (eql (car p) 1)) (eql (nth 1 a) 0)))
      (not (acl2::tp-get :cached next))))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair
      (:instance s260-sampled-command-from-invariant (rx (cadr p)))
      (:instance s260-no-cache-before-launch-from-reference (rx (cadr p)))
      (:instance s260-reset-reference-cycle (rx (cadr p)) (state0 s)))
    :in-theory (union-theories '(s260-command-invariant mv-nth (:e zp) (:e acl2::tp-reset) (:e acl2::tp-get) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-prefix-has-no-cached-tokens
 (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
           (s260-command-invariant prior fixed s g) (not (acl2::tp-get :cached s)))
      (not (acl2::tp-get :cached (s260-reference-after-pins pins edge rom s))))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
        :in-theory (union-theories '(s260-induct-before-step s260-before-accepted-step-p acl2::tp-pins-p
             s260-reference-after-pins endp atom car-cons cdr-cons) (theory 'minimal-theory)))
        ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin (p (car pins)))
                   (:instance s260-cache-before-launch-on-binary-pins (p (car pins))))
          :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (s260-reference-after-pins pins edge rom s))
          :in-theory (union-theories '(endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-legal-first-plan
 (let ((cursor (list 1 0 0 0 0 0 0 0 0 (1- n))) (plan (list (acl2::tp-plan 0 n) 0 0)))
  (implies (and (posp n) (<= n 128))
   (and (s14-progress-domain cursor) (equal (acl2::m5d-logical-cursor cursor) plan)
        (equal (acl2::m5d-clock-budget plan) (+ 284832 (* 2656040 n) (* 6080 n (1- n)))))))
 :hints (("Goal" :use (s260-last-position-width
        (:instance s14-accepted-range-enters-progress-domain (first 0) (limit (1- n)))
        (:instance acl2::m5d-entry-is-precisely-the-requested-tp-plan (acl2::pos 0) (acl2::limit (1- n)))
        (:instance acl2::m5d-exact-clock-count-for-any-cached-start (acl2::pos 0) (acl2::count n))
        (:instance acl2::m5d-prefix-entry-has-full-clock-budget (acl2::plan (acl2::tp-plan 0 n))))
    :in-theory (e/d (posp natp) (acl2::m5d-logical-cursor acl2::m5d-clock-budget acl2::tp-plan acl2::tp-plan-clocks s14-progress-domain s14-clock-rank)))))
(defthmd s260-first-launch-after-reset-has-no-cached-tokens
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)))
   (not (acl2::tp-get :cached (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :use ((:instance s260-reference-prefix-has-no-cached-tokens (pins history) (edge 1) (s (acl2::tp-reset))
              (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (g nil))
        (:instance s260-reset-command-invariant (fixed (s260-source-configuration)) (rx 1) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))))
    :in-theory (union-theories '(s260-post-reset-state (:e acl2::tp-get) (:e acl2::tp-reset) (:e bitp)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (n (len (acl2::tp-get :tape ref))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (edge (1+ (len history))) ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom ref))
       (cursor (s260-saved-cursor launched fixed)) (plan (s260-reference-coordinate next)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                 (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx))
      (and (s14-progress-domain cursor) (equal cursor (list 1 0 0 0 0 0 0 0 0 (1- n)))
           (equal (acl2::m5d-logical-cursor cursor) plan) (equal plan (list (acl2::tp-plan 0 n) 0 0))
           (equal (acl2::m5d-clock-budget plan) (+ 284832 (* 2656040 n) (* 6080 n (1- n))))
           (equal (acl2::tp-get :owner next) edge) (not effects) (not commit))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-launch-context-from-reset s260-first-launch-after-reset-has-no-cached-tokens
       (:instance s260-first-launch-loads-complete-cursor (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
       (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
       (:instance s260-launched-reference-plan (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
       (:instance s260-legal-first-plan (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
     :in-theory (union-theories '(s260-command-invariant posp (:type-prescription len)) (theory 'minimal-theory)))) :rule-classes nil)
(defthm stories260k-rtl-compute-clocks-after-the-first-step-follow-its-reference-plan
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (n (len (acl2::tp-get :tape ref))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv next & &) (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom ref))
       (final (s260-saved-cursor (s260-state-after-pins segment launched fixed) fixed))
       (finish (acl2::m5d-logical-cursor final)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                 (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (s260-compute-segment-p segment launched fixed))
      (and (equal finish (s260-program-after-clocks (len segment) (s260-reference-coordinate next)))
           (equal (acl2::m5d-clock-budget finish) (- (+ 284832 (* 2656040 n) (* 6080 n (1- n))) (len segment))))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
         (:instance stories260k-rtl-uninterrupted-compute-prefix-follows-the-reference-schedule
              (history segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))))
        :in-theory (theory 'minimal-theory))) :rule-classes nil)
