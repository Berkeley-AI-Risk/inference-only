(in-package "SV")

(include-book "source-record-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observer-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s260-front-sample (s)
  (list (s260-port-values (s260-rx-paths) s) (s260-port-values (s260-serial-output-paths :parser) s)))
(defund s260-front-input (s)
  (s260-port-values '("rst_n" "uart_rx" "sending" "busy" "done" "length") s))
(defund s260-rx-ports-match (s)
  (equal (s260-port-values '("rx_valid" "rx_byte") s)
         (s260-port-values '(("rx" . "byte_valid_o") ("rx" . "byte_o")) s)))
(defthmd s260-checked-service-byte-wires
  (s260-projected-circuit-okp '("rx_valid" "rx_byte") '(("rx" . "byte_valid_o") ("rx" . "byte_o"))
                              '("v" "b") '("v" "b") (cadr (s260-machine)) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-eval-byte-variables
  (equal (svexlist-eval '("v" "b") (pairlis$ '("v" "b") (s260-port-values '(("rx" . "byte_valid_o") ("rx" . "byte_o")) s)))
         (s260-port-values '(("rx" . "byte_valid_o") ("rx" . "byte_o")) s))
  :hints (("Goal" :in-theory (enable s260-port-values svexlist-eval svex-eval svex-env-lookup svex-kind svex-var->name pairlis$))))
(defthmd s260-actual-service-byte-wires
  (s260-rx-ports-match (mv-nth 1 (s260-service-rise prior pins fixed)))
  :hints (("Goal" :use (s260-checked-service-byte-wires
           (:instance s260-projected-circuit-denotes (outputs '("rx_valid" "rx_byte"))
               (inputs '(("rx" . "byte_valid_o") ("rx" . "byte_o"))) (locals '("v" "b")) (exprs '("v" "b"))
               (table (cadr (s260-machine))) (pins '(("clk" . 0))) (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))
           (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-rx-ports-match s260-eval-byte-variables s260-service-rise s260-half-from-driving-env
                      mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-front-env-matches-pins
  (implies (s260-rx-ports-match pre)
     (equal (pairlis$ *s14-parser-inputs* (s260-port-values (s260-serial-input-paths :parser) pre))
            (s14-front-env (s260-front-sample pre) (s260-front-input pre))))
  :hints (("Goal" :in-theory (union-theories '(s260-rx-ports-match s260-front-sample s260-front-input s14-front-env s14-parser-env
               s260-port-values (:e s260-rx-paths) (:e s260-serial-input-paths) (:e s260-serial-output-paths) nth
               acl2::car-cdr-elim cons-equal (:e zp) (:e binary-+) endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                            (theory 'minimal-theory)))))
(defthmd s260-checked-front-clear-equation
  (equal (nth 2 (s260-serial-equations :dispatch)) *s14-clear-eq*)
  :hints (("Goal" :in-theory (union-theories '((:e s260-serial-equations) (:e nth)) (theory 'minimal-theory)))))
(defthmd s260-front-clear-at-index
  (equal (nth 2 (svexlist-eval (s260-serial-equations :dispatch) env)) (svex-eval *s14-clear-eq* env))
  :hints (("Goal" :in-theory (union-theories '((:e s260-serial-equations) svexlist-eval (:e endp) (:e car) (:e cdr)
            nth (:e zp) (:e binary-+) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-front-control-indices
  (and (equal (nth 2 (s260-port-values (s260-serial-output-paths :dispatch) pre)) (s260-pin "clear" pre))
       (equal (nth 0 (s260-front-input pre)) (s260-pin "rst_n" pre))
       (equal (nth 1 (s260-front-input pre)) (s260-pin "uart_rx" pre)))
  :hints (("Goal" :in-theory (enable s260-front-input s260-pin s260-port-values))))
(defthmd s260-actual-front-external-inputs
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
    (let ((i (s260-front-input (mv-nth 1 (s260-service-rise prior pins fixed)))))
      (and (equal (nth 0 i) (car pins)) (equal (nth 1 i) (cadr pins)))))
  :hints (("Goal" :use (s260-rx-input-signals (:instance s260-front-control-indices (pre (mv-nth 1 (s260-service-rise prior pins fixed)))))
           :in-theory (union-theories '(s260-pin s260-port-values cons-equal (:e endp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-front-matches-clear-step
  (implies (and (s260-serial-group-holds :dispatch pre post) (s260-serial-group-holds :parser pre post) (s260-rx-ports-match pre)
                (equal (s260-port-values (s260-rx-paths) post)
                       (s14-rx-next (s260-port-values (s260-rx-paths) pre) (nth 1 (s260-front-input pre)) (nth 0 (s260-front-input pre)))))
    (equal (list (s260-pin "clear" pre) (s260-front-sample post))
           (s14-clear-step (s260-front-sample pre) (s260-front-input pre))))
  :hints (("Goal" :use (s260-front-env-matches-pins s260-front-control-indices
             (:instance s260-front-clear-at-index (env (s14-front-env (s260-front-sample pre) (s260-front-input pre)))))
           :expand ((s260-front-sample post))
           :in-theory (union-theories '(s260-serial-group-holds s14-clear-step return-last (:e s260-serial-nextp)
               (:e s260-serial-local-names) (:e s260-serial-input-paths) (:e s260-serial-equations) s260-front-sample car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
(defthmd s260-actual-front-step
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
    (b* (((mv & pre post) (s260-service-rise prior pins fixed)))
      (equal (list (s260-pin "clear" pre) (s260-front-sample post))
             (s14-clear-step (s260-front-sample pre) (s260-front-input pre)))))
  :hints (("Goal" :use (stories260k-rtl-serial-interface-is-the-uarts-parser-and-reply-machine s260-source-rx-rising-edge
                 s260-actual-service-byte-wires s260-actual-front-external-inputs
                 (:instance s260-front-matches-clear-step (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (post (mv-nth 2 (s260-service-rise prior pins fixed))))
                 (:instance s260-one-serial-group-holds (group :parser) (groups *s260-serial-groups*)
                      (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (post (mv-nth 2 (s260-service-rise prior pins fixed))))
                 (:instance s260-one-serial-group-holds (group :dispatch) (groups *s260-serial-groups*)
                      (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (post (mv-nth 2 (s260-service-rise prior pins fixed)))))
           :in-theory (union-theories '(s260-bit-pins-are-four-state (:e member-equal)) (theory 'minimal-theory)))))

(defund s260-saved-front (prior fixed)
  (list (s260-register-view (s260-rx-paths) prior fixed)
        (s260-register-view (s260-serial-output-paths :parser) prior fixed)))
(defthmd s260-carry-front
  (b* (((mv next pre post) (s260-service-rise prior pins fixed)))
    (and (equal (s260-saved-front next fixed) (s260-front-sample post))
         (implies (equal (car pins) 1) (equal (s260-front-sample pre) (s260-saved-front prior fixed)))))
  :hints (("Goal" :use (s260-rx-carry
                        (:instance stories260k-rtl-clock-carries-serial-and-cursor-registers-into-the-following-sample (group :parser)))
           :in-theory (union-theories '(s260-rx-reg-state s260-carried-register-paths s260-saved-front s260-front-sample
                              (:e eq) (:e member-equal)) (theory 'minimal-theory)))))
(defthmd s260-checked-parser-reset
  (and (s260-ports-in-scope-p (s260-serial-output-paths :parser) (s260-reset-register-keys))
       (equal (s260-port-values (s260-serial-output-paths :parser) (s260-reset-register-snapshot)) (cadr *s14-reset-front*)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-ports-in-scope-p) (:e s260-serial-output-paths)
             (:e s260-reset-register-keys) (:e s260-port-values) (:e s260-reset-register-snapshot) (:e car) (:e cdr))
                                 (theory 'minimal-theory)))))
(defthmd s260-saved-front-after-reset
  (equal (s260-saved-front (mv-nth 0 (s260-service-rise prior (list 0 rx) fixed)) fixed) *s14-reset-front*)
  :hints (("Goal" :use (s260-checked-parser-reset s260-reset-saves-receiver
             stories260k-rtl-reset-initializes-service-parser-uarts-and-core-cursor
             (:instance s260-carry-front (pins (list 0 rx))) (:instance s260-rx-carry (pins (list 0 rx)))
             (:instance s260-extract-agrees-on-measured-paths (paths (s260-serial-output-paths :parser)) (keys (s260-reset-register-keys))
                      (env (mv-nth 2 (s260-service-rise prior (list 0 rx) fixed)))))
           :in-theory (union-theories '(s260-saved-front s260-rx-reg-state s260-front-sample (:e s260-rx-after-reset) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
(defthmd s260-any-reset-saves-front
  (implies (equal (car pins) 0)
           (equal (s260-saved-front (mv-nth 0 (s260-service-rise prior pins fixed)) fixed) *s14-reset-front*))
  :hints (("Goal" :use (s260-reset-ignores-pin-list-tail (:instance s260-saved-front-after-reset (rx (cadr pins))))
           :in-theory (theory 'minimal-theory))))
(defthmd s260-clear-is-low-on-reset
  (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise prior (list 0 rx) fixed))) 0)
  :hints (("Goal" :use (s260-quiet-reset-state
             (:instance s260-reset-bit-low (path "clear") (pre (mv-nth 1 (s260-instrumented-rise prior (list 0 rx) fixed))))
             (:instance s260-pin-in-both-machine-samples (pins (list 0 rx)) (path "clear")))
           :in-theory (union-theories '((:e s260-reset-bit-p) (:e svar) (:e s260-machine) (:e car) (:e cdr) (:e svex-lookup))
                                      (theory 'minimal-theory)))))
(defthmd s260-ref-front-on-reset
  (implies (equal (nth 0 i) 0)
           (equal (s14-ref-clear-step v i) (list 0 (list (acl2::tp-rx-reset) nil))))
  :hints (("Goal" :in-theory (union-theories '(s14-ref-clear-step acl2::tp-packet (:e s14-clear-frame-p)
                  mv-nth (:e zp) car-cons cdr-cons (:e eql)) (theory 'minimal-theory)))))
(defund s260-front-control-permitted (i)
  (or (equal (nth 0 i) 0) (s14-control-samplep i)))
(defthmd s260-measured-clear-and-prefix
  (b* (((mv next pre post) (s260-service-rise prior pins fixed))
       (after (s260-saved-front next fixed)) (i (s260-front-input pre)) (old (s260-saved-front prior fixed)))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (s14-frontp old) (s260-front-control-permitted i))
      (and (s14-frontp after)
           (equal (list (s260-pin "clear" pre) (s14-front-view (s260-front-sample post)))
                  (s14-ref-clear-step (s14-front-view old) i)))))
  :hints (("Goal" :cases ((equal (car pins) 0))
           :use (s260-carry-front s260-actual-front-external-inputs s260-any-reset-saves-front s260-actual-front-step
              s260-reset-ignores-pin-list-tail (:instance s260-clear-is-low-on-reset (rx (cadr pins)))
              (:instance s260-ref-front-on-reset (i (s260-front-input (mv-nth 1 (s260-service-rise prior pins fixed))))
                       (v (s14-front-view (s260-saved-front prior fixed))))
              (:instance s14-serial-clear-one-clock
                       (s (s260-front-sample (mv-nth 1 (s260-service-rise prior pins fixed))))
                       (i (s260-front-input (mv-nth 1 (s260-service-rise prior pins fixed))))))
           :in-theory (union-theories '(s260-front-control-permitted bitp (:e s14-frontp) (:e s14-front-view) (:e acl2::tp-rx-reset)
               car-cons cdr-cons) (theory 'minimal-theory)))))
(defun s260-front-contexts (rows)
  (if (endp rows) nil (cons (s260-front-input (caar rows)) (s260-front-contexts (cdr rows)))))
(defun s260-permitted-front-history (inputs)
  (if (endp inputs) t (and (s260-front-control-permitted (car inputs)) (s260-permitted-front-history (cdr inputs)))))
(defun s260-actual-clear-and-prefixes (rows)
  (if (endp rows) nil
    (cons (list (s260-pin "clear" (caar rows)) (s14-front-view (s260-front-sample (cadar rows))))
          (s260-actual-clear-and-prefixes (cdr rows)))))
(defthmd s260-clear-step-projections
  (implies (equal (list c v) (s14-ref-clear-step v0 i))
           (and (equal (car (s14-ref-clear-step v0 i)) c)
                (equal (cadr (s14-ref-clear-step v0 i)) v)))
  :hints (("Goal" :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))))


(defthmd s260-front-history-from-valid-state
  (let ((rows (s260-source-trace pins prior fixed)))
    (implies (and (acl2::tp-pins-p pins) (s260-permitted-front-history (s260-front-contexts rows)) (s14-frontp (s260-saved-front prior fixed)))
      (equal (s260-actual-clear-and-prefixes rows) (s14-front-history (s260-front-contexts rows) (s14-front-view (s260-saved-front prior fixed)) nil))))
  :hints (("Goal" :induct (s260-source-trace pins prior fixed)
           :in-theory (union-theories '(s260-source-trace s260-permitted-front-history s260-front-contexts
              acl2::tp-pins-p s260-actual-clear-and-prefixes s14-front-history endp atom car-cons cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s260-measured-clear-and-prefix (pins (car pins))) (:instance s260-carry-front (pins (car pins)))
             (:instance s260-clear-step-projections (c (s260-pin "clear" (mv-nth 1 (s260-service-rise prior (car pins) fixed))))
                 (v (s14-front-view (s260-front-sample (mv-nth 2 (s260-service-rise prior (car pins) fixed)))))
                 (v0 (s14-front-view (s260-saved-front prior fixed))) (i (s260-front-input (mv-nth 1 (s260-service-rise prior (car pins) fixed))))))
           :expand ((s260-source-trace pins prior fixed) (acl2::tp-pins-p pins))
           :in-theory (union-theories '(s260-permitted-front-history s260-front-contexts s260-actual-clear-and-prefixes s14-front-history
              endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-parser-tracks-reference-packet-prefixes-and-decodes-clear
  (let ((rows (cdr (s260-configured-run-from-reset history powerup))))
    (implies (and (acl2::tp-pins-p history) (s260-permitted-front-history (s260-front-contexts rows)))
      (equal (s260-actual-clear-and-prefixes rows)
             (s14-front-history (s260-front-contexts rows) (list (acl2::tp-rx-reset) nil) nil))))
  :hints (("Goal" :use ((:instance s260-front-history-from-valid-state (pins history) (fixed (s260-source-configuration))
                         (prior (mv-nth 0 (s260-service-rise
                         (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup) '(0 1) (s260-source-configuration)))))
                       (:instance s260-saved-front-after-reset (rx 1) (fixed (s260-source-configuration))
                         (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))))
           :expand ((:free (prior fixed) (s260-source-trace (cons '(0 1) history) prior fixed)))
           :in-theory (union-theories '(s260-configured-run-from-reset (:e s14-frontp) (:e s14-front-view) (:e acl2::tp-rx-reset)
                   car-cons cdr-cons endp atom (:e consp)) (theory 'minimal-theory))))
  :rule-classes nil)
