(in-package "SV")

(include-book "source-command-continuation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

; The cached prefix is strictly shorter than every nonempty tape.

(defund s260-command-has-an-uncached-token-unless-empty (s)
  (let ((n (len (acl2::tp-get :tape s)))
        (cached (nfix (acl2::tp-get :cached s))))
    (if (equal n 0) (equal cached 0) (< cached n))))

(defthmd s260-the-command-count-update-keeps-an-uncached-token-unless-empty
  (implies (s260-command-has-an-uncached-token-unless-empty s)
           (let ((n (s260-command-next-length s)) (cached (s260-command-next-cached s)))
             (if (equal n 0) (equal cached 0) (< cached n))))
  :hints (("Goal" :in-theory (e/d (s260-command-has-an-uncached-token-unless-empty
                         s260-command-next-length s260-command-next-cached)
                        (s260-nonrunning-actions acl2::tp-get nfix)))))

(defthmd s260-a-command-pin-keeps-the-uncached-token-condition
  (b* (((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
                  (s260-command-state-with-cache-p prior fixed s g)
                  (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0))
                  (s260-command-has-an-uncached-token-unless-empty s))
             (s260-command-has-an-uncached-token-unless-empty ref)))
  :hints (("Goal" :cases ((equal (car p) 1)) :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair s260-the-command-count-update-keeps-an-uncached-token-unless-empty
                 (:instance s260-reset-reference-cycle (rx (cadr p)) (state0 s))
                 (:instance s260-sampled-command-with-cache (rx (cadr p)))
                 (:instance s260-reference-command-maintains-cached-ram-unless-cleared (rx (cadr p)))
                 (:instance s260-command-bits-agree-with-reference-cycle (rx (cadr p))))
           :in-theory (union-theories '(s260-command-has-an-uncached-token-unless-empty
                         s260-command-state-with-cache-p
                         (:e acl2::tp-get) (:e acl2::tp-reset) (:e len) (:e nfix) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-commands-before-step-keep-the-uncached-token-condition
  (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                (s260-command-state-with-cache-p prior fixed s g)
                (s260-command-has-an-uncached-token-unless-empty s))
           (s260-command-has-an-uncached-token-unless-empty
             (s260-reference-after-pins pins edge rom s)))
  :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
           :in-theory (union-theories '(s260-induct-before-step endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s260-a-command-pin-keeps-the-uncached-token-condition (p (car pins)))
                                (:instance s260-command-at-binary-pin-with-cache (p (car pins)) (rest nil) (records nil)))
           :expand ((acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                    (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom car-cons cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

; An accepted launch loads the positions from the cached count and tape length.

(defthmd s260-reference-launches-the-plan-from-the-cached-count
 (b* ((a (s260-nonrunning-actions s)) (n (len (acl2::tp-get :tape s))) ((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
   (implies (and (not (acl2::tp-get :plan s)) (eql (nth 1 a) 1))
     (and (equal (s260-reference-coordinate next) (list (acl2::tp-plan (nfix (acl2::tp-get :cached s)) (- n (nfix (acl2::tp-get :cached s)))) 0 0))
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

(defconst *s260-saved-core-fault-zero* '(((:var ("core" . "fault") . 1) . 0)))

(defund s260-fault-free-parked-launch-inputs ()
  (append (s260-parked-inputs) *s260-saved-core-fault-zero*))

(defconst *s260-launch-core-controls*
  (s260-child-paths '("core") '("busy" "fault" "rst_n" "bad_issue" "bad_result")))

(defthmd s260-parked-fault-free-launch-port-equations
  (and (s260-exact-integer-ports-p *s260-launch-core-controls* (s260-instrumented-ports)
                                  (s260-fault-free-parked-launch-inputs) '(0 0 1 0 0))
       (s260-internal-keys-p *s260-saved-core-fault-zero*)
       (s260-projected-circuit-okp '(("core" . "first_pos")) '("cached") '("c") '((concat 7 "c" 0))
                                      (s260-instrumented-ports) '(("clk" . 0))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-exact-integer-ports-p)
                          (:e s260-fault-free-parked-launch-inputs) (:e s260-internal-keys-p)
                          (:e s260-instrumented-ports) (:e s260-projected-circuit-okp))
                                      (theory 'minimal-theory)))))

(defthmd s260-parked-fault-free-edge-supplies-launch-controls
  (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (s260-binding-agrees-p (s260-parked-bits) prior)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior))
             (equal (s260-port-values *s260-launch-core-controls* pre) '(0 0 1 0 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-parked-fault-free-launch-port-equations s260-parked-sample-bindings s260-first-cursor-checked
                 (:instance s260-internal-bindings-see-prior (bits *s260-saved-core-fault-zero*) (level 0) (rst 1))
                 (:instance s260-exact-integer-ports-denote (paths *s260-launch-core-controls*) (table (s260-instrumented-ports))
                   (bindings (s260-fault-free-parked-launch-inputs)) (words '(0 0 1 0 0))
                   (env (s260-driving-env prior 0 1 rx fixed))))
           :in-theory (union-theories '(s260-fault-free-parked-launch-inputs s260-identity-bindings-append
                         s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-launch-first-position-pin-is-the-low-seven-cached-bits
  (b* (((mv & pre &) (s260-instrumented-rise prior pins fixed)))
    (equal (s260-pin '("core" . "first_pos") pre) (4vec-concat 7 (s260-pin "cached" pre) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-parked-fault-free-launch-port-equations
                 (:instance s260-instrumented-combinational-ports
                   (outputs '(("core" . "first_pos"))) (inputs '("cached")) (locals '("c"))
                   (exprs '((concat 7 "c" 0)))))
           :in-theory (e/d (s260-port-values s260-pin svexlist-eval svex-eval svex-apply svex-env-lookup)
                           (4vec-concat s260-instrumented-rise s260-projected-circuit-okp
                            s260-instrumented-ports)))))


(defthmd s260-in-range-warm-start-has-both-position-widths
  (implies (and (posp n) (<= n 128) (< (nfix cached) n))
           (and (unsigned-byte-p 7 (nfix cached)) (unsigned-byte-p 7 (1- n))))
  :hints (("Goal" :in-theory (enable posp nfix natp unsigned-byte-p integer-range-p))))

(defthmd s260-warm-start-fields-in-the-advance-environment
  (implies (and (equal (s260-port-values *s260-launch-core-controls* pre) '(0 0 1 0 0))
                (equal (s260-port-values *s260-launch-service-pins* pre) (list 0 1 limit))
                (equal (s260-pin '("core" . "first_pos") pre) initial)
                (integerp initial) (integerp limit))
           (let ((env (s260-source-advance-env pre)))
             (and (s260-binding-agrees-p *s260-launch-controls* env)
                  (equal (svex-env-lookup "first_pos" env) initial)
                  (equal (svex-env-lookup "last_pos" env) limit))))
  :hints (("Goal" :in-theory (enable s260-source-advance-env s260-port-values
                            s260-pin s260-binding-agrees-p svex-env-lookup))))

(defthmd s260-values-of-warm-launch-registers
  (implies (and (unsigned-byte-p 7 (svex-env-lookup "first_pos" env))
                (unsigned-byte-p 7 (svex-env-lookup "last_pos" env)))
           (equal (svexlist-eval '(1 0 0 0 0 0 0 0 (concat 7 "first_pos" 0) (concat 7 "last_pos" 0)) env)
                  (list 1 0 0 0 0 0 0 0 (svex-env-lookup "first_pos" env)
                                        (svex-env-lookup "last_pos" env))))
  :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-apply 4vec-concat 4vec->upper
                              4vec->lower 2vec-p 2vec->val unsigned-byte-p integer-range-p))))

(defthmd s260-warm-start-sets-the-next-controller-fields
  (implies (and (s260-binding-agrees-p *s260-launch-controls* env)
                (unsigned-byte-p 7 (svex-env-lookup "first_pos" env))
                (unsigned-byte-p 7 (svex-env-lookup "last_pos" env)))
           (equal (svexlist-eval *s260-advance-regs* env)
                  (list 1 0 0 0 0 0 0 0 (svex-env-lookup "first_pos" env)
                                        (svex-env-lookup "last_pos" env))))
  :hints (("Goal"
           :use (s260-checked-source-launch-pins
                 (:instance s260-specialized-expressions-denote (xs *s260-advance-regs*)
                   (bindings *s260-launch-controls*)))
           :in-theory (union-theories '(s260-values-of-warm-launch-registers)
                                      (theory 'minimal-theory)))))

(defthmd s260-accepted-nonrunning-step-has-a-tape-of-at-most-128
  (implies (equal (nth 1 (s260-nonrunning-actions s)) 1)
           (and (posp (len (acl2::tp-get :tape s)))
                (<= (len (acl2::tp-get :tape s)) 128)))
  :hints (("Goal" :use ((:instance s260-accepted-step-is-a-frame
                          (n (len (acl2::tp-get :tape s))) (frame (s260-nonrunning-frame s))))
           :in-theory (union-theories '(s260-nonrunning-actions posp (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthmd s260-warm-launch-samples-the-reference-position-limits
  (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (n (len (acl2::tp-get :tape s))) (cached (nfix (acl2::tp-get :cached s))))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (and (equal (s260-port-values *s260-launch-service-pins* pre) (list 0 1 (1- n)))
                  (equal (s260-pin '("core" . "first_pos") pre) cached)
                  (unsigned-byte-p 7 cached) (unsigned-byte-p 7 (1- n)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-physical-command-with-cache s260-accepted-nonrunning-step-has-a-tape-of-at-most-128
                 s260-nonrunning-facts-at-launch s260-checked-source-launch-pins
                 (:instance s260-in-range-warm-start-has-both-position-widths
                   (n (len (acl2::tp-get :tape s))) (cached (acl2::tp-get :cached s)))
                 (:instance s260-launch-first-position-pin-is-the-low-seven-cached-bits (pins (list 1 rx)))
                 (:instance s260-lower-pin-is-address (width 7) (x (nfix (acl2::tp-get :cached s))))
                 (:instance s260-instrumented-combinational-ports (outputs *s260-launch-service-pins*)
                   (inputs '("clear" "start" "length")) (locals '("c" "s" "n")) (exprs *s260-launch-wires*)
                   (pins (list 1 rx)))
                 (:instance s260-launch-wires-for-first-and-last-position (n (len (acl2::tp-get :tape s)))))
           :in-theory (union-theories '(s260-launch-source-length-and-actions eql
                         s260-command-has-an-uncached-token-unless-empty posp
                         (:type-prescription len) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-warm-step-loads-the-complete-reference-cursor
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (n (len (acl2::tp-get :tape s))) (cached (nfix (acl2::tp-get :cached s))))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (equal (s260-saved-cursor next fixed) (list 1 0 0 0 0 0 0 0 cached (1- n)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-warm-launch-samples-the-reference-position-limits
                 s260-parked-fault-free-edge-supplies-launch-controls
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-service-launch-cursor-equation (pins (list 1 rx)))
                 (:instance s260-original-groups-on-both-edges (pins (list 1 rx)) (paths *s260-launch-core-controls*))
                 (:instance s260-original-groups-on-both-edges (pins (list 1 rx)) (paths *s260-launch-service-pins*))
                 (:instance s260-same-command-contact
                   (pins (list 1 rx)) (path '("core" . "first_pos")))
                 (:instance s260-warm-start-fields-in-the-advance-environment
                   (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
                   (initial (nfix (acl2::tp-get :cached s))) (limit (1- (len (acl2::tp-get :tape s)))))
                 (:instance s260-warm-start-sets-the-next-controller-fields
                   (env (s260-source-advance-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-same-service-state
                         s260-bit-pins-are-four-state (:type-prescription nfix) (:type-prescription len)
                         (:e 4vec-p) (:e s260-projected-paths-known-p)
                         (:e s260-original-name-p) (:e s260-machine) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-warm-start-installs-a-legal-plan
  (b* ((cursor (list 1 0 0 0 0 0 0 0 cached (1- n))) (remaining (- n cached))
       (plan (acl2::tp-plan cached remaining)))
    (implies (and (natp cached) (natp n) (< cached n) (<= n 128))
             (and (s14-progress-domain cursor)
                  (consp plan) (acl2::m5d-positive-blocks plan)
                  (equal (acl2::m5d-logical-cursor cursor) (list plan 0 0))
                  (equal (acl2::m5d-clock-budget (list plan 0 0))
                         (+ 284832 (* 2656040 remaining) (* 12160 cached remaining)
                            (* 6080 remaining (1- remaining)))))))
  :hints (("Goal"
           :use ((:instance s260-in-range-warm-start-has-both-position-widths)
                 (:instance s14-accepted-range-enters-progress-domain (first cached) (limit (1- n)))
                 (:instance acl2::m5d-entry-is-precisely-the-requested-tp-plan
                   (acl2::pos cached) (acl2::limit (1- n)))
                 (:instance acl2::m5d-generated-plan-contains-only-live-blocks (acl2::pos cached) (n (- n cached)))
                 (:instance acl2::m5d-exact-clock-count-for-any-cached-start (acl2::pos cached) (acl2::count (- n cached)))
                 (:instance acl2::m5d-prefix-entry-has-full-clock-budget (acl2::plan (acl2::tp-plan cached (- n cached)))))
           :in-theory (union-theories '(posp natp nfix (:e equal) (:e unary--) (:e binary-+)
                         associativity-of-+ commutativity-of-+ acl2::commutativity-2-of-+
                         acl2::fold-consts-in-+ unicity-of-0 fix)
                                      (theory 'minimal-theory)))))

(defthmd s260-warm-launch-aligns-the-physical-controller-and-reference-plan
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s))
       (n (len (acl2::tp-get :tape s))) (cached (nfix (acl2::tp-get :cached s)))
       (remaining (- n cached)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (and (s260-core-matches-running-model next fixed model rom)
                  (equal (acl2::m5d-reference-cursor model)
                         (list (acl2::tp-plan cached remaining) 0 0))
                  (equal (acl2::m5d-clock-budget (acl2::m5d-reference-cursor model))
                         (+ 284832 (* 2656040 remaining) (* 12160 cached remaining)
                            (* 6080 remaining (1- remaining)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-warm-step-loads-the-complete-reference-cursor
                 s260-reference-launches-the-plan-from-the-cached-count
                 s260-accepted-nonrunning-step-has-a-tape-of-at-most-128
                 s260-reference-at-launch-is-quiet s260-reference-launch-tape-and-serial-prefix
                 (:instance s260-warm-start-installs-a-legal-plan
                   (n (len (acl2::tp-get :tape s))) (cached (nfix (acl2::tp-get :cached s))))
                 (:instance s260-launched-reference-cursor-is-the-actual-cursor
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
                 (:instance s260-model-with-a-fresh-plan-is-valid
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))
                   (plan (acl2::tp-plan (nfix (acl2::tp-get :cached s))
                                      (- (len (acl2::tp-get :tape s)) (nfix (acl2::tp-get :cached s)))))))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-command-has-an-uncached-token-unless-empty
                         s260-core-matches-running-model s260-reference-coordinate eql natp posp
                         (:type-prescription len) (:type-prescription nfix) (:e equal) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; A permitted compute edge, reset, or a command in a fault-free parked state leaves the fault bit zero.

(defthmd s260-parked-fault-successors-are-zero
  (and (s260-next-bits-okp *s260-saved-core-fault-zero* *s260-reset-low-pins* (car (s260-machine)))
       (s260-next-bits-okp *s260-saved-core-fault-zero* (s260-fault-free-parked-launch-inputs) (car (s260-machine)))
       (s260-internal-keys-p *s260-saved-core-fault-zero*))
  :hints (("Goal" :in-theory (union-theories '((:e s260-next-bits-okp) (:e s260-fault-free-parked-launch-inputs)
                          (:e s260-machine) (:e car) (:e s260-internal-keys-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-warm-parked-input-bindings
  (implies (and (s260-binding-agrees-p (s260-parked-bits) prior)
                (s260-binding-agrees-p *s260-saved-core-fault-zero* prior))
           (s260-binding-agrees-p (s260-fault-free-parked-launch-inputs)
                                  (s260-driving-env prior 0 1 rx fixed)))
  :hints (("Goal" :use (s260-parked-fault-successors-are-zero s260-parked-sample-bindings s260-first-cursor-checked
                 (:instance s260-internal-bindings-see-prior (bits *s260-saved-core-fault-zero*) (level 0) (rst 1)))
           :in-theory (union-theories '(s260-fault-free-parked-launch-inputs s260-identity-bindings-append)
                                      (theory 'minimal-theory)))))

(defthmd s260-fault-is-zero-after-reset-or-a-fault-free-parked-edge
  (b* (((mv next & &) (s260-instrumented-rise prior (list rst rx) fixed)))
    (implies (and (bitp rx)
                  (or (equal rst 0)
                      (and (equal rst 1) (s260-binding-agrees-p (s260-parked-bits) prior)
                           (s260-binding-agrees-p *s260-saved-core-fault-zero* prior))))
             (s260-binding-agrees-p *s260-saved-core-fault-zero* next)))
  :hints (("Goal" :cases ((equal rst 0)) :do-not '(preprocess)
           :use (s260-parked-fault-successors-are-zero s260-warm-parked-input-bindings s260-low-driving-agrees
                 (:instance s260-next-bits-follow (bits *s260-saved-core-fault-zero*) (next (car (s260-machine)))
                   (rst 0) (bindings *s260-reset-low-pins*))
                 (:instance s260-next-bits-follow (bits *s260-saved-core-fault-zero*) (next (car (s260-machine)))
                   (rst 1) (bindings (s260-fault-free-parked-launch-inputs))))
           :in-theory (union-theories '(s260-instrumented-rise s260-bit-pins-are-four-state
                         mv-nth (:e zp) (:e 4vec-p) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-fault-remains-zero-through-the-binary-command-prefix
  (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                (s260-command-state-with-cache-p prior fixed s g)
                (s260-binding-agrees-p *s260-saved-core-fault-zero* prior))
           (s260-binding-agrees-p *s260-saved-core-fault-zero*
                                  (s260-state-after-pins pins prior fixed)))
  :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
           :in-theory (union-theories '(s260-induct-before-step endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin-with-cache (p (car pins)) (rest nil) (records nil))
                                (:instance s260-binary-pin-is-a-pair (p (car pins)))
                                (:instance s260-fault-is-zero-after-reset-or-a-fault-free-parked-edge
                                  (rst (caar pins)) (rx (cadar pins))))
           :expand ((acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                    (s260-state-after-pins pins prior fixed))
           :in-theory (union-theories '(s260-command-state-with-cache-p bitp (:e equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-state-after-pins pins prior fixed))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

(defthmd s260-high-phase-fault-port-is-the-saved-core-fault
  (b* ((paths '(("core" . "fault"))) (keys (strip-cars *s260-saved-core-fault-zero*))
       (table (s260-instrumented-ports)) (next (car (s260-machine))))
    (and (s260-projected-paths-known-p paths table)
         (s260-key-list-known keys next)
         (equal (s260-reply-quiet-expressions paths t)
                (s260-parked-next-exprs *s260-saved-core-fault-zero* next '(("clk" . 0) ("rst_n" . 1))))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-machine)
                   (:e strip-cars) (:e s260-projected-paths-known-p) (:e s260-key-list-known)
                   (:e s260-reply-quiet-expressions) (:e s260-parked-next-exprs)
                   (:e car) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-released-edge-saves-the-high-phase-core-fault
  (b* (((mv next & post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (equal (s260-core-pin "fault" post) 0))
             (s260-binding-agrees-p *s260-saved-core-fault-zero* next)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-high-phase-fault-port-is-the-saved-core-fault
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-equal-specialized-successors-denote-equal-high-phase-values
                   (next (car (s260-machine)))
                   (xs (s260-port-rhses '(("core" . "fault")) (s260-instrumented-ports)))
                   (ys (s260-key-rhses (strip-cars *s260-saved-core-fault-zero*) (car (s260-machine))))))
           :in-theory (union-theories '(s260-instrumented-rise s260-reply-quiet-expressions s260-parked-next-exprs
                 s260-raised-expressions-denote s260-specialized-expressions-denote
                 s260-key-rhses-denote s260-projected-expressions-denote s260-bit-pins-are-four-state
                 s260-port-values s260-core-pin s260-pin s260-key-values s260-binding-agrees-p
                 mv-nth (:e zp) (:e 4vec-p) (:e strip-cars) (:e svar-p) (:e consp) endp atom cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-fault-pin-is-the-second-cursor-field
  (equal (nth 1 (s260-port-values (s260-cursor-outputs t) post))
         (s260-core-pin "fault" post))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin s260-cursor-outputs))))

(defthmd s260-running-cursor-has-a-zero-next-fault
  (implies (s260-binding-agrees-p *s260-running-bindings* env)
           (equal (nth 1 (svexlist-eval *s260-advance-regs* env)) 0))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-specialized-expressions-denote
                   (xs (list (nth 1 *s260-advance-regs*))) (bindings *s260-running-bindings*)))
           :in-theory (union-theories '(svexlist-eval s260-literal-word-evaluates
                         nth (:e zp) (:e binary-+) (:e s260-specialize-expressions)
                         (:e nth) (:e consp) (:e svexlist-eval) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-each-permitted-running-clock-leaves-the-saved-fault-zero
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv & pre &) (s260-service-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (s14-progress-domain (s260-saved-cursor prior fixed))
                  (s260-compute-edge-permitted-p pre))
             (s260-binding-agrees-p *s260-saved-core-fault-zero* next)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-saves-the-high-phase-core-fault
                 (:instance s260-same-command-contact (pins (list 1 rx)) (path '("core" . "fault")))
                 (:instance s260-service-launch-cursor-equation (pins (list 1 rx)))
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-domain-establishes-running-signals (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-running-sample-agrees-with-the-controller (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-running-cursor-has-a-zero-next-fault (env (s260-source-advance-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
                 (:instance s260-fault-pin-is-the-second-cursor-field (post (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-core-pin s260-bit-pins-are-four-state (:e s260-original-name-p) (:e 4vec-p)
                         car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Establish the launch state after the first commit and the intervening command prefix.

(defthmd s260-first-commit-provides-a-fault-free-command-state-with-an-uncached-token
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p))) (edge (+ origin (len segment)))
       (prior (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv after & &) (s260-instrumented-rise prior p fixed))
       ((mv final & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running))
             (and (s260-binding-agrees-p *s260-saved-core-fault-zero* after)
                  (s260-command-has-an-uncached-token-unless-empty final))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 s260-the-first-commit-marks-exactly-the-input-tape-as-cached
                 (:instance s260-the-first-step-counts-match-without-assumed-computation
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-each-permitted-running-clock-leaves-the-saved-fault-zero
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx)))
           :in-theory (union-theories '(s260-command-has-an-uncached-token-unless-empty
                         s260-physical-counts-match-reference s260-core-matches-running-model
                         s260-exp-state-after-the-appended-pin s260-exp-reference-after-the-appended-pin
                         nfix natp (:type-prescription len) (:e equal) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-next-command-prefix-establishes-the-warm-launch-context
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (g (s260-compute-ghost-after-pins whole launched fixed origin rom running nil))
       (before-next (s260-state-after-pins suffix after fixed))
       (model-next (s260-reference-after-pins suffix edge rom ref))
       (ghost-next (s260-serializer-after-pins suffix after fixed g)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref))
             (and (s260-command-state-with-cache-p before-next fixed model-next ghost-next)
                  (s260-command-has-an-uncached-token-unless-empty model-next)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* before-next))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-commit-restores-the-command-state-with-a-populated-cache
                 s260-first-commit-provides-a-fault-free-command-state-with-an-uncached-token
                 (:instance s260-v2-and-command-state-through-command-prefix
                   (pins suffix) (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (edge (+ origin (len (append segment (list (list 1 finish-rx))))))
                   (prior (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                launched (s260-source-configuration)))
                   (s (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                         launched (s260-source-configuration) origin (s260-trained-tensors) running nil)))
                 (:instance s260-commands-before-step-keep-the-uncached-token-condition
                   (pins suffix) (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (edge (+ origin (len (append segment (list (list 1 finish-rx))))))
                   (prior (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                launched (s260-source-configuration)))
                   (s (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                         launched (s260-source-configuration) origin (s260-trained-tensors) running nil)))
                 (:instance s260-fault-remains-zero-through-the-binary-command-prefix
                   (pins suffix) (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (edge (+ origin (len (append segment (list (list 1 finish-rx))))))
                   (prior (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                launched (s260-source-configuration)))
                   (s (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                         launched (s260-source-configuration) origin (s260-trained-tensors) running nil))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin s260-exp-reference-after-the-appended-pin
                         natp (:type-prescription len))
                                      (theory 'minimal-theory)))))

; The accepted launch establishes the observer's owner and the reference plan.

(defthmd s260-warm-launch-consumes-one-v2-record
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed))
      ((mv record &) (s260-observe-source-edge pre post edge ghost)) ((mv ref & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 1))
     (and (equal record '(((:uart-tx . 1)) nil))
          (equal (acl2::tp-v2-matches (cons p rest) (cons record records) edge rom s)
                 (acl2::tp-v2-matches rest records (1+ edge) rom ref)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-pair-by-length (r (mv-nth 0 (s260-observe-source-edge (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)) (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)) edge ghost)))) s260-physical-command-effects-and-counts-with-cache s260-transmitter-after-command-with-cache
         s260-nonrunning-facts-at-launch s260-reference-at-launch-is-quiet
         (:instance s260-observed-record-reports-physical-tx (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                     (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
    :expand ((:free (r rs) (acl2::tp-v2-matches (cons (list 1 rx) rest) (cons r rs) edge rom s)))
    :in-theory (union-theories '(s260-command-state-with-cache-p s260-reply-after-command s260-nonrunning-effects (:e binary-append)
                (:e s260-pin-word) (:e acl2::tp-tx-pin) (:e acl2::tp-v2-effects-okp) car-cons cdr-cons endp atom (:e consp)
                (:e equal) (:e len) (:e true-listp) (:e car) (:e cdr)) (theory 'minimal-theory)))))

(defthmd s260-physical-owner-at-warm-launch
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
   (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g) (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                 (s260-command-has-an-uncached-token-unless-empty s)
                 (eql (nth 1 (s260-nonrunning-actions s)) 1))
      (equal (mv-nth 1 (s260-observe-source-edge pre post edge ghost)) (list edge nil))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-warm-step-loads-the-complete-reference-cursor
       (:instance s260-measured-busy-after-rise (pins (list 1 rx))) s260-parked-contacts-with-cache s260-physical-command-with-cache
       s260-nonrunning-facts-at-launch
       (:instance s260-observer-adopts-launch-edge (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                  (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
     :in-theory (union-theories '(s260-same-command-contact (:e s260-original-name-p) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-warm-launch-establishes-the-core-cursor-and-observed-owner
  (b* ((lp (list 1 rx))
       ((mv next pre post) (s260-instrumented-rise prior lp fixed))
       ((mv model & &) (acl2::tp-cycle lp edge rom s))
       ((mv record owner) (s260-observe-source-edge pre post edge ghost))
       (n (len (acl2::tp-get :tape s)))
       (cached (nfix (acl2::tp-get :cached s))) (remaining (- n cached)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (and (s260-core-matches-running-model next fixed model rom)
                  (equal (s260-saved-cursor next fixed) (list 1 0 0 0 0 0 0 0 cached (1- n)))
                  (equal (acl2::m5d-reference-cursor model) (list (acl2::tp-plan cached remaining) 0 0))
                  (equal (acl2::m5d-clock-budget (acl2::m5d-reference-cursor model))
                         (+ 284832 (* 2656040 remaining) (* 12160 cached remaining)
                            (* 6080 remaining (1- remaining))))
                  (equal record '(((:uart-tx . 1)) nil))
                  (equal owner (list edge nil)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-warm-launch-aligns-the-physical-controller-and-reference-plan
                 s260-warm-step-loads-the-complete-reference-cursor
                 s260-physical-owner-at-warm-launch
                 (:instance s260-warm-launch-consumes-one-v2-record (rest nil) (records nil)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-next-accepted-step-after-first-commit-aligns-core-and-launch-record
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (before-next (s260-state-after-pins suffix after fixed))
       (model-next (s260-reference-after-pins suffix edge rom ref))
       (launch-edge (+ edge (len suffix)))
       (launch-pin (list 1 next-rx))
       ((mv next pre post) (s260-instrumented-rise before-next launch-pin fixed))
       ((mv next-model & &) (acl2::tp-cycle launch-pin launch-edge rom model-next))
       ((mv record owner) (s260-observe-source-edge pre post launch-edge ghost))
       (n (len (acl2::tp-get :tape model-next)))
       (cached (nfix (acl2::tp-get :cached model-next))) (remaining (- n cached)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref)
                  (bitp next-rx) (equal (nth 1 (s260-nonrunning-actions model-next)) 1))
             (and (s260-core-matches-running-model next fixed next-model rom)
                  (equal (s260-saved-cursor next fixed) (list 1 0 0 0 0 0 0 0 cached (1- n)))
                  (equal (acl2::m5d-reference-cursor next-model) (list (acl2::tp-plan cached remaining) 0 0))
                  (equal (acl2::m5d-clock-budget (acl2::m5d-reference-cursor next-model))
                         (+ 284832 (* 2656040 remaining) (* 12160 cached remaining)
                            (* 6080 remaining (1- remaining))))
                  (equal record '(((:uart-tx . 1)) nil))
                  (equal owner (list launch-edge nil)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-next-command-prefix-establishes-the-warm-launch-context
                 (:instance s260-warm-launch-establishes-the-core-cursor-and-observed-owner
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx next-rx)
                   (edge (+ (+ origin (len (append segment (list (list 1 finish-rx))))) (len suffix)))
                   (prior (s260-state-after-pins suffix
                           (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                           (s260-source-configuration)))
                   (s (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                         (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                    origin (s260-trained-tensors) running)))
                   (g (s260-serializer-after-pins suffix
                         (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                         (s260-source-configuration)
                         (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                           launched (s260-source-configuration) origin (s260-trained-tensors) running nil)))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-the-next-accepted-step-starts-at-the-first-uncached-token
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (first-pin (list 1 rx)) (finish-pin (list 1 finish-rx)) (next-pin (list 1 next-rx))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv running & &) (acl2::tp-cycle first-pin owner rom before))
       (whole (append segment (list finish-pin)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle finish-pin (+ origin (len segment)) rom model))
       (completed (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (model-next (s260-reference-after-pins suffix edge rom completed))
       (launch-edge (+ edge (len suffix)))
       (prefix (append history (cons first-pin (append whole suffix))))
       (prior (s260-state-after-pins prefix (s260-post-reset-state powerup) fixed))
       ((mv next & &) (s260-instrumented-rise prior next-pin fixed))
       ((mv next-model & &) (acl2::tp-cycle next-pin launch-edge rom model-next))
       (records (s260-observed-from-reset (append prefix (list next-pin)) powerup))
       (n (len (acl2::tp-get :tape model-next)))
       (cached (nfix (acl2::tp-get :cached model-next))) (remaining (- n cached)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom completed)
                  (bitp next-rx) (equal (nth 1 (s260-nonrunning-actions model-next)) 1))
             (and (s260-core-matches-running-model next fixed next-model rom)
                  (equal (s260-saved-cursor next fixed) (list 1 0 0 0 0 0 0 0 cached (1- n)))
                  (equal (acl2::m5d-reference-cursor next-model) (list (acl2::tp-plan cached remaining) 0 0))
                  (equal (acl2::m5d-clock-budget (acl2::m5d-reference-cursor next-model))
                         (+ 284832 (* 2656040 remaining) (* 12160 cached remaining)
                            (* 6080 remaining (1- remaining))))
                  (equal (nthcdr launch-edge records) '((((:uart-tx . 1)) nil))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-records-after-any-prefix-of-the-physical-history
                   (prefix (append history (cons (list 1 rx) (append (append segment (list (list 1 finish-rx))) suffix))))
                   (suffix (list (list 1 next-rx))))
                 (:instance s260-next-accepted-step-after-first-commit-aligns-core-and-launch-record
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))
                   (ghost (s260-observer-after-pins
                           (append history (cons (list 1 rx) (append (append segment (list (list 1 finish-rx))) suffix)))
                           (s260-post-reset-state powerup) (s260-source-configuration) 1 nil))))
           :expand ((:free (q f seg) (s260-state-after-pins (cons (list 1 rx) seg) q f))
                    (:free (q f i g) (s260-observed-trace (list (list 1 next-rx)) q f i g))
                    (:free (q f i g) (s260-observed-trace nil q f i g))
                    (len (cons (list 1 rx) (append (append segment (list (list 1 finish-rx))) suffix))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-exp-state-after-pins-appends
                         acl2::len-of-append associativity-of-+ commutativity-of-+ acl2::commutativity-2-of-+
                         acl2::fold-consts-in-+ (:type-prescription len) (:e binary-+) (:e endp)
                         (:e s260-observed-trace) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
