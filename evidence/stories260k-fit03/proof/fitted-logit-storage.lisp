(in-package "SV")
(include-book "fitted-head-score-write"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-logit-port-bits (plane field start width)
  (ts-head-score-word-bits (concatenate 'string "logit_" (str::natstr plane) field) start width))

(defun ts-logit-enabled (plane writep)
  (car (ts-logit-port-bits plane (if writep "_ce" "_read_ce") 0 1)))

(defun ts-logit-address-bits (plane writep)
  (ts-logit-port-bits plane (if writep "_addr" "_read_addr") 5 9))

(defun ts-logit-base (plane writep)
  (svex-call 'concat (list 5 0 (ts-row-pack-bits (ts-logit-address-bits plane writep)))))

(defun ts-logit-input-bits (plane)
  (ts-logit-port-bits plane "_data" 0 32))

(defun ts-logit-old-register (plane register)
  (svex-var (s14-public-register-key (ts-head-score-logit-port plane register))))

(defun ts-logit-register-name (writep)
  (if writep "ram_MEM" "bp_reg_sync"))

(defun ts-logit-expected-write (plane)
  (let* ((en (ts-logit-enabled plane t))
         (base (ts-logit-base plane t))
         (old (ts-logit-old-register plane "ram_MEM"))
         (update (ts-row-install-lanes 32 base (ts-logit-input-bits plane) old)))
    (svex-rewrite-top (svex-call 'concat (list 16384 (svex-call '?* (list en update old)) 0)))))

(defun ts-logit-expected-read (plane)
  (let* ((en (ts-logit-enabled plane nil))
         (base (ts-logit-base plane nil))
         (old (ts-logit-old-register plane "ram_MEM"))
         (framed (svex-call 'concat (list 16384 old (4vec-x))))
         (q (ts-logit-old-register plane "bp_reg_sync")))
    (svex-rewrite-top (svex-call 'concat (list 32 (ts-row-read-lanes 32 0 base en framed q) 0)))))

(defun ts-logit-storage-form-pair (plane writep)
  (list (ts-row-fitted-state-form (ts-head-score-logit-port plane (ts-logit-register-name writep)))
        (if writep (ts-logit-expected-write plane) (ts-logit-expected-read plane))))

(local (defun ts-logit-prove-storage-form (plane writep name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((pair (ts-logit-storage-form-pair plane writep))
       (leaves (ts-row-form-leaves 50 (car pair) (cadr pair)))
       (- (cw "Checking fitted logit plane ~x0, write ~x1, with ~x2 leaf comparisons.~%"
              plane writep (len leaves)))
       (proofs (ts-row-form-leaf-certificates leaves)))
    (value
     `(defthmd ,name
        (equal (svex-eval (car (ts-logit-storage-form-pair ,plane ,writep)) env)
               (svex-eval (cadr (ts-logit-storage-form-pair ,plane ,writep)) env))
        :hints (("Goal"
                 :use ((:instance ts-row-form-certificates-entail-edge-equivalence
                                  (fuel 50) (a (car (ts-logit-storage-form-pair ,plane ,writep)))
                                  (b (cadr (ts-logit-storage-form-pair ,plane ,writep))) (proofs ',proofs)))
                 :in-theory (union-theories '((:e ts-logit-storage-form-pair) (:e car) (:e cdr)
                                              (:e ts-row-form-leaves) (:e ts-row-form-leaf-certificates-ok))
                                            (theory 'minimal-theory))
                 :do-not-induct t)))))))

(make-event (ts-logit-prove-storage-form 0 t 'ts-logit-low-write-equation state))
(make-event (ts-logit-prove-storage-form 1 t 'ts-logit-high-write-equation state))
(make-event (ts-logit-prove-storage-form 0 nil 'ts-logit-low-read-equation state))
(make-event (ts-logit-prove-storage-form 1 nil 'ts-logit-high-read-equation state))

(defthmd ts-logit-port-form-denotes-the-physical-state-after-the-clock
  (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1)))
           (equal (svex-env-lookup (s14-public-register-key
                                    (ts-head-score-logit-port plane (ts-logit-register-name writep)))
                                   (ts-row-state-after prior (list rst rx)))
                  (svex-eval (if writep (ts-logit-expected-write plane) (ts-logit-expected-read plane))
                             (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock
                                   (name (ts-head-score-logit-port plane (ts-logit-register-name writep))))
                         (:instance ts-logit-low-write-equation (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-logit-high-write-equation (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-logit-low-read-equation (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-logit-high-read-equation (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-logit-storage-form-pair ts-logit-register-name ts-row-state-after member-equal
                                        (:e member-equal) (:e mv-nth) mv-nth
                                        car-cons cdr-cons) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-logit-registers-are-absent-from-static-bindings
  (implies (and (member-equal plane '(0 1)) (member-equal register '("ram_MEM" "bp_reg_sync")))
           (let ((key (s14-public-register-key (ts-head-score-logit-port plane register))))
             (and (not (svex-env-boundp key (caddr (ts-machine-tables))))
                  (not (svex-env-boundp key '(("service_rst_n" . 0) ("uart_rx_d" . 0)))))))
  :hints (("Goal" :cases ((equal plane 0) (equal register "ram_MEM"))
           :in-theory (union-theories '((:e ts-machine-tables) (:e ts-head-score-logit-port)
                                        (:e s14-public-register-key) (:e svex-env-boundp)
                                        member-equal (:e member-equal) (:e car) (:e cdr) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-logit-old-register-comes-from-the-pre-edge-state
  (implies (and (member-equal plane '(0 1)) (member-equal register '("ram_MEM" "bp_reg_sync")))
           (equal (svex-eval (ts-logit-old-register plane register) (ts-row-edge-env rst rx prior))
                  (svex-env-lookup (s14-public-register-key (ts-head-score-logit-port plane register)) prior)))
  :hints (("Goal" :use ts-logit-registers-are-absent-from-static-bindings
           :cases ((equal plane 0) (equal register "ram_MEM"))
           :in-theory (union-theories '(ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        ts-logit-old-register ts-probability-variable-is-its-environment-binding
                                        svex-env-lookup-of-append (:e s14-public-register-key)
                                        (:e ts-head-score-logit-port) (:e svar-p) (:e svar-fix)
                                        (:e equal) member-equal (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-logit-write-syntax-denotes-the-port
  (let* ((en (ts-logit-enabled plane t))
         (old (ts-logit-old-register plane "ram_MEM")))
    (implies (bitp (svex-eval en env))
             (equal (svex-eval (ts-logit-expected-write plane) env)
                    (4vec-concat 16384
                                 (if (equal (svex-eval en env) 1)
                                     (svex-eval (ts-row-install-lanes 32 (ts-logit-base plane t)
                                                                     (ts-logit-input-bits plane) old) env)
                                   (svex-eval old env))
                                 0))))
  :hints (("Goal" :in-theory (union-theories '(ts-logit-expected-write svex-rewrite-top-correct
                                               ts-row-eval-constant-width-concat ts-row-eval-enabled-expression
                                               ts-row-eval-of-integer (:e integerp) (:e natp))
                                             (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-read-syntax-denotes-the-port
  (let* ((en (ts-logit-enabled plane nil))
         (base (ts-logit-base plane nil))
         (old (ts-logit-old-register plane "ram_MEM"))
         (q (ts-logit-old-register plane "bp_reg_sync")))
    (implies (and (bitp (svex-eval en env)) (natp (svex-eval base env))
                  (unsigned-byte-p 32 (+ 32 (svex-eval base env))))
             (equal (svex-eval (ts-logit-expected-read plane) env)
                    (4vec-concat 32
                      (if (equal (svex-eval en env) 1)
                          (4vec-part-select (svex-eval base env) 32
                                            (4vec-concat 16384 (svex-eval old env) (4vec-x)))
                        (4vec-part-select 0 32 (svex-eval q env)))
                      0))))
  :hints (("Goal" :in-theory (e/d (ts-logit-expected-read svex-rewrite-top-correct
                                   ts-row-eval-constant-width-concat ts-row-read-lanes-form-selected-slice
                                   ts-row-eval-of-integer)
                                  (ts-logit-enabled ts-logit-base ts-logit-old-register ts-row-read-lanes
                                   svex-eval svex-eval-when-fncall svex-eval-of-svex-call))
           :do-not-induct t))))

(defthmd ts-logit-read-edge-captures-the-addressed-pre-edge-word
  (let* ((env (ts-row-edge-env rst rx prior))
         (ram (s14-public-register-key (ts-head-score-logit-port plane "ram_MEM")))
         (q (s14-public-register-key (ts-head-score-logit-port plane "bp_reg_sync"))))
    (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1)) (unsigned-byte-p 9 row)
                  (equal (svex-eval (ts-logit-enabled plane nil) env) 1)
                  (equal (svex-eval (ts-logit-base plane nil) env) (* 32 row)))
             (equal (svex-env-lookup q (ts-row-state-after prior (list rst rx)))
                    (4vec-part-select (* 32 row) 32 (svex-env-lookup ram prior)))))
  :hints (("Goal" :use (ts-row-base-is-an-eligible-read-address
                        (:instance ts-logit-port-form-denotes-the-physical-state-after-the-clock (writep nil))
                        (:instance ts-logit-read-syntax-denotes-the-port (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-logit-old-register-comes-from-the-pre-edge-state (register "ram_MEM"))
                        (:instance ts-row-word-ignores-upper-end-of-physical-plane
                                   (word (svex-eval (ts-logit-old-register plane "ram_MEM")
                                                    (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '((:e bitp) (:e member-equal) (:e equal) (:e ts-logit-register-name))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-logit-write-edge-changes-only-the-addressed-row
  (let* ((env (ts-row-edge-env rst rx prior))
         (ram (s14-public-register-key (ts-head-score-logit-port plane "ram_MEM")))
         (enabled (svex-eval (ts-logit-enabled plane t) env))
         (index (+ (* 32 probe) off)))
    (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1)) (bitp enabled)
                  (unsigned-byte-p 9 probe) (unsigned-byte-p 5 off)
                  (implies (equal enabled 1)
                           (and (unsigned-byte-p 9 row)
                                (equal (svex-eval (ts-logit-base plane t) env) (* 32 row)))))
             (equal (s14-scratch-vector-bit 16384 index
                      (svex-env-lookup ram (ts-row-state-after prior (list rst rx))))
                    (if (and (equal enabled 1) (equal probe row))
                        (4vec-concat 1 (svex-eval (nth off (ts-logit-input-bits plane)) env) 0)
                      (s14-scratch-vector-bit 16384 index (svex-env-lookup ram prior))))))
  :hints (("Goal" :use ((:instance ts-row-probe-lane-is-in-range (row probe))
                         (:instance ts-row-plane-bit-ignores-upper-framing
                                    (index (+ (* 32 probe) off))
                                    (word (svex-eval (ts-logit-old-register plane "ram_MEM")
                                                     (ts-row-edge-env rst rx prior))))
                         (:instance ts-row-plane-bit-ignores-upper-framing
                                    (index (+ (* 32 probe) off))
                                    (word (svex-eval (ts-row-install-lanes 32 (ts-logit-base plane t)
                                                                           (ts-logit-input-bits plane)
                                                                           (ts-logit-old-register plane "ram_MEM"))
                                                     (ts-row-edge-env rst rx prior))))
                         (:instance ts-logit-port-form-denotes-the-physical-state-after-the-clock (writep t))
                         (:instance ts-logit-write-syntax-denotes-the-port (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-logit-old-register-comes-from-the-pre-edge-state (register "ram_MEM"))
                         (:instance ts-row-install-alters-one-address
                                    (env (ts-row-edge-env rst rx prior))
                                    (base (ts-logit-base plane t))
                                    (old (ts-logit-old-register plane "ram_MEM"))
                                    (lanes (ts-logit-input-bits plane))))
           :in-theory (union-theories '((:e bitp) (:e member-equal) (:e equal) (:e ts-logit-register-name))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-logit-physical-output ()
  (ts-head-score-word-form "logit_read_data" 40))

(defun ts-logit-joined-output ()
  (svex-call 'concat
             (list 32 (ts-logit-old-register 0 "bp_reg_sync")
                   (s14-public-limit-term 8 (ts-logit-old-register 1 "bp_reg_sync")))))

(make-event
 (b* ((lhs (ts-logit-physical-output))
      (rhs (ts-logit-joined-output))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
   (value
    `(defthmd ts-logit-physical-output-equals-the-two-read-registers
       (equal (svex-eval (ts-logit-physical-output) env)
              (svex-eval (ts-logit-joined-output) env))
       :hints (("Goal"
                :use ((:instance s14-public-verified-outputs-agree
                                 (lhs (ts-logit-physical-output)) (rhs (ts-logit-joined-output))
                                 (masks nil) (proof ',proof)))
                :in-theory (union-theories '((:e ts-logit-physical-output) (:e ts-logit-joined-output)
                                             (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                                             (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment)
                                           (theory 'minimal-theory))
                :do-not-induct t))))))

(defthmd ts-logit-physical-output-is-the-joined-state-word
  (equal (svex-eval (ts-logit-physical-output) (ts-row-edge-env rst rx prior))
         (4vec-concat 32
                      (svex-env-lookup (s14-public-register-key
                                        (ts-head-score-logit-port 0 "bp_reg_sync")) prior)
                      (4vec-concat 8
                                   (svex-env-lookup (s14-public-register-key
                                                     (ts-head-score-logit-port 1 "bp_reg_sync")) prior)
                                   0)))
  :hints (("Goal" :use ((:instance ts-logit-physical-output-equals-the-two-read-registers
                                   (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-logit-old-register-comes-from-the-pre-edge-state
                                    (plane 0) (register "bp_reg_sync"))
                         (:instance ts-logit-old-register-comes-from-the-pre-edge-state
                                    (plane 1) (register "bp_reg_sync")))
           :in-theory (union-theories '(ts-logit-joined-output s14-public-limit-term
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        (:e member-equal) (:e natp) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund ts-logit-memory-lane (plane row off prior)
  (s14-scratch-vector-bit 16384 (+ (* 32 row) off)
    (svex-env-lookup (s14-public-register-key (ts-head-score-logit-port plane "ram_MEM")) prior)))

(defun ts-logit-ready-write-edges-p (plane history prior)
  (if (endp history) t
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (enable (svex-eval (ts-logit-enabled plane t) env))
           (base (svex-eval (ts-logit-base plane t) env)))
      (and (bitp (car pins)) (bitp (cadr pins)) (bitp enable)
           (or (equal enable 0)
               (and (unsigned-byte-p 9 (logtail 5 base))
                    (equal base (* 32 (logtail 5 base)))))
           (ts-logit-ready-write-edges-p plane (cdr history) (ts-row-state-after prior pins))))))

(defun ts-logit-last-written-lane (plane probe off history prior held)
  (if (endp history) held
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (enable (svex-eval (ts-logit-enabled plane t) env))
           (base (svex-eval (ts-logit-base plane t) env))
           (value (if (and (equal enable 1) (equal (logtail 5 base) probe))
                      (4vec-concat 1 (svex-eval (nth off (ts-logit-input-bits plane)) env) 0)
                    held)))
      (ts-logit-last-written-lane plane probe off (cdr history)
                                  (ts-row-state-after prior pins) value))))

(defthmd ts-logit-memory-lane-is-its-last-physical-write
  (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 9 probe) (unsigned-byte-p 5 off)
                (ts-logit-ready-write-edges-p plane history prior))
           (equal (ts-logit-memory-lane plane probe off (ts-row-replay history prior))
                  (ts-logit-last-written-lane plane probe off history prior
                                              (ts-logit-memory-lane plane probe off prior))))
  :hints (("Goal" :induct (ts-row-replay history prior)
           :in-theory (union-theories '(ts-row-replay ts-logit-ready-write-edges-p ts-logit-last-written-lane)
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-logit-write-edge-changes-only-the-addressed-row
                            (rst (caar history)) (rx (cadar history))
                            (row (logtail 5 (svex-eval (ts-logit-base plane t)
                                                       (ts-row-edge-env (caar history) (cadar history) prior))))))
           :in-theory (union-theories '(ts-row-replay ts-logit-ready-write-edges-p ts-logit-last-written-lane
                                        ts-logit-memory-lane
                                        ts-row-state-after (:e bitp) (:e equal) (:e cdr) (:e car) (:e consp)
                                        (:e mv-nth) (:e zp) (:e not) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd ts-logit-captured-lane-is-its-last-physical-write
  (let* ((before (ts-row-replay prefix prior))
         (env (ts-row-edge-env rst rx before))
         (q (s14-public-register-key (ts-head-score-logit-port plane "bp_reg_sync"))))
    (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 5 off)
                  (ts-logit-ready-write-edges-p plane prefix prior)
                  (equal (svex-eval (ts-logit-enabled plane nil) env) 1)
                  (equal (svex-eval (ts-logit-base plane nil) env) (* 32 row)))
             (equal (4vec-part-select off 1 (svex-env-lookup q (ts-row-state-after before (list rst rx))))
                    (ts-logit-last-written-lane plane row off prefix prior
                                                (ts-logit-memory-lane plane row off prior)))))
  :hints (("Goal" :use ((:instance ts-logit-read-edge-captures-the-addressed-pre-edge-word
                                   (prior (ts-row-replay prefix prior)))
                         (:instance ts-logit-memory-lane-is-its-last-physical-write
                                    (history prefix) (probe row))
                         (:instance ts-row-lane-of-read-word-is-the-physical-memory-bit
                                    (word (svex-env-lookup
                                           (s14-public-register-key (ts-head-score-logit-port plane "ram_MEM"))
                                           (ts-row-replay prefix prior)))))
           :in-theory (union-theories '(ts-logit-memory-lane) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
