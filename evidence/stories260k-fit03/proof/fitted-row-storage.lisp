(in-package "SV")
(include-book "fitted-contact"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "row-form-congruence"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-row-raw-state-form (name)
  (b* ((table (ts-machine-tables))
       (rhs (svex-lookup (s14-public-register-key name) (car table))))
    (s14-public-rising-form (or rhs (svex-quote (4vec-x))) (car table) (caddr table))))

(defun ts-row-fitted-state-form (name)
  (b* ((table (ts-machine-tables))
       (const (s14-public-quote-env (caddr table))))
    (with-fast-alist const (svex-rewrite-top (svex-compose (ts-row-raw-state-form name) const)))))

(defun ts-row-contact-name (plane port i)
 (concatenate 'string "row_memory_" (str::natstr plane) "_" port "[" (str::natstr i) "]"))
(defun ts-row-pre-contact-term (name)
 (b* ((table (ts-machine-tables)) (probes (cadr table))
      (env (acons "core_clk" 0 (s14-public-quote-env (caddr table)))))
  (with-fast-alist env (svex-rewrite-top (svex-compose (svex-lookup name probes) env)))))
(defun ts-row-contact-bits (n plane port index)
 (if (zp n) nil (cons (ts-row-pre-contact-term (ts-row-contact-name plane port index))
                     (ts-row-contact-bits (1- n) plane port (1+ index)))))
(defun ts-row-pack-bits (bits)
 (if (endp bits) 0 (svex-call 'concat (list 1 (car bits) (ts-row-pack-bits (cdr bits))))))
(defun ts-row-state-path (plane word)
 (cons "sampler" (cons (concatenate 'string "rows_rows_0_" (str::natstr plane) "_s") word)))
(defun ts-row-bit-address (base bit)
 (if (zp bit) base (svex-call 'concat (list 32 (svex-call '+ (list base bit)) 0))))
(defun ts-row-install-lanes (n base inputs old)
 (if (zp n) old
  (let* ((bit (logxor (- 32 n) 24))
         (idx (ts-row-bit-address base bit)))
    (svex-call 'partinst (list idx 1 (ts-row-install-lanes (1- n) base inputs old) (nth bit inputs))))))
(defun ts-row-expected-write (plane)
 (let* ((base (svex-call 'concat (list 5 0 (ts-row-pack-bits (ts-row-contact-bits 9 plane "ADA" 0)))))
        (inputs (ts-row-contact-bits 32 plane "DI" 0))
        (old (svex-var (make-svar :name (ts-row-state-path plane "ram_MEM") :delay 1)))
        (en (ts-row-pre-contact-term (concatenate 'string "row_memory_" (str::natstr plane) "_CEA")))
        (updated (ts-row-install-lanes 32 base inputs old)))
   (svex-rewrite-top (svex-call 'concat (list 16384 (svex-call '?* (list en updated old)) 0)))))
(defun ts-row-read-lanes (n bit base en raw q)
 (if (zp n) 0
   (let* ((idx (ts-row-bit-address base bit))
          (word (svex-call 'partsel (list idx 1 raw)))
          (hold (if (zp bit) q (svex-call 'rsh (list bit q))))
          (sel (svex-call '?* (list en word hold))))
      (svex-call 'concat (list 1 sel (ts-row-read-lanes (1- n) (1+ bit) base en raw q))))))
(defun ts-row-expected-read (plane)
 (let* ((base (svex-call 'concat (list 5 0 (ts-row-pack-bits (ts-row-contact-bits 9 plane "ADB" 0)))))
        (old (svex-var (make-svar :name (ts-row-state-path plane "ram_MEM") :delay 1)))
        (raw (svex-call 'concat (list 16384 old (4vec-x))))
        (en (ts-row-pre-contact-term (concatenate 'string "row_memory_" (str::natstr plane) "_CEB")))
        (q (svex-var (make-svar :name (ts-row-state-path plane "bp_reg_sync") :delay 1))))
   (svex-rewrite-top (svex-call 'concat (list 32 (ts-row-read-lanes 32 0 base en raw q) 0)))))

(defun ts-row-storage-form-pair (plane writep)
  (if writep
      (list (ts-row-fitted-state-form (ts-row-state-path plane "ram_MEM"))
            (ts-row-expected-write plane))
    (list (ts-row-fitted-state-form (ts-row-state-path plane "bp_reg_sync"))
          (ts-row-expected-read plane))))

(defun ts-prove-row-storage-form (plane writep name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((pair (ts-row-storage-form-pair plane writep))
       (leaves (ts-row-form-leaves 50 (car pair) (cadr pair)))
       (- (cw "Checking sampler memory plane ~x0, write ~x1, with ~x2 leaf comparisons.~%"
              plane writep (len leaves)))
       (proofs (ts-row-form-leaf-certificates leaves)))
    (value
     `(defthmd ,name
        (equal (svex-eval (car (ts-row-storage-form-pair ,plane ,writep)) env)
               (svex-eval (cadr (ts-row-storage-form-pair ,plane ,writep)) env))
        :hints (("Goal"
                 :use ((:instance ts-row-form-certificates-entail-edge-equivalence
                                  (fuel 50) (a (car (ts-row-storage-form-pair ,plane ,writep)))
                                  (b (cadr (ts-row-storage-form-pair ,plane ,writep))) (proofs ',proofs)))
                 :in-theory (union-theories '((:e ts-row-storage-form-pair) (:e car) (:e cdr)
                                              (:e ts-row-form-leaves) (:e ts-row-form-leaf-certificates-ok))
                                            (theory 'minimal-theory))
                 :do-not-induct t))))))

(make-event (ts-prove-row-storage-form 0 t 'ts-fitted-low-row-memory-write state))
(make-event (ts-prove-row-storage-form 1 t 'ts-fitted-high-row-memory-write state))
(make-event (ts-prove-row-storage-form 0 nil 'ts-fitted-low-row-memory-read state))
(make-event (ts-prove-row-storage-form 1 nil 'ts-fitted-high-row-memory-read state))

(defund ts-row-edge-env (rst rx prior)
  (s14-public-base-env rst rx (caddr (ts-machine-tables)) prior))

(local (defthmd ts-row-static-parameters-are-an-environment
  (svex-env-p (caddr (ts-machine-tables)))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e svex-env-p) (:e car) (:e cdr))
                                            (theory 'minimal-theory))))))

(local (defthmd ts-row-static-parameters-exclude-inputs
  (let ((params (caddr (ts-machine-tables))))
    (and (not (svex-env-boundp "service_rst_n" params))
         (not (svex-env-boundp "uart_rx_d" params))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e svex-env-boundp)
                                             (:e car) (:e cdr))
                                            (theory 'minimal-theory))))))

(local (defthmd ts-row-eval-of-unknown
  (equal (svex-eval (svex-quote (4vec-x)) env) (4vec-x))
  :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd ts-row-repeated-parameters-do-not-change-lookups
  (implies (and (not (svex-env-boundp "service_rst_n" params))
                (not (svex-env-boundp "uart_rx_d" params)))
           (equal (svex-env-lookup name (append params (s14-public-base-env rst rx params prior)))
                  (svex-env-lookup name (s14-public-base-env rst rx params prior))))
  :hints (("Goal" :in-theory (enable s14-public-base-env svex-env-lookup svex-env-boundp
                                     svex-env-fix svar-fix)))))

(local (defthmd ts-row-repeated-parameters-give-similar-environments
  (svex-envs-similar (append (caddr (ts-machine-tables)) (ts-row-edge-env rst rx prior))
                     (ts-row-edge-env rst rx prior))
  :hints (("Goal" :use (ts-row-static-parameters-exclude-inputs
                        (:instance ts-row-repeated-parameters-do-not-change-lookups
                                   (params (caddr (ts-machine-tables)))
                                   (name (svex-envs-similar-witness
                                          (append (caddr (ts-machine-tables)) (ts-row-edge-env rst rx prior))
                                          (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '(svex-envs-similar ts-row-edge-env) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-row-specialization-preserves-state-form
  (equal (svex-eval (ts-row-fitted-state-form name) (ts-row-edge-env rst rx prior))
         (svex-eval (ts-row-raw-state-form name) (ts-row-edge-env rst rx prior)))
  :hints (("Goal" :use (ts-row-static-parameters-are-an-environment
                        ts-row-repeated-parameters-give-similar-environments
                        (:instance svex-eval-env-congruence
                                   (x (ts-row-raw-state-form name))
                                   (env (append (caddr (ts-machine-tables)) (ts-row-edge-env rst rx prior)))
                                   (env2 (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-row-fitted-state-form svex-eval-of-svex-compose
                                        svex-rewrite-top-correct s14-eval-quoted-public-params)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-row-state-form-denotes-actual-observed-clock
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-env-lookup (s14-public-register-key name)
                                   (mv-nth 0 (ts-machine-rise prior (list rst rx))))
                  (svex-eval (ts-row-fitted-state-form name) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use
           (ts-row-specialization-preserves-state-form
            (:instance s14-public-rising-form-meaning
                       (seq (car (ts-machine-tables))) (params (caddr (ts-machine-tables)))
                       (rhs (or (svex-lookup (s14-public-register-key name) (car (ts-machine-tables)))
                                (svex-quote (4vec-x))))))
           :in-theory (union-theories
             '(ts-machine-rise ts-machine-half-clock ts-row-raw-state-form ts-row-edge-env
               s14-public-base-env ts-row-static-parameters-are-an-environment
               svex-env-lookup-of-svex-alist-eval ts-row-eval-of-unknown
               mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
             (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-row-port-form-denotes-actual-observed-clock
  (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1)))
           (equal (svex-env-lookup (s14-public-register-key
                                    (ts-row-state-path plane (if writep "ram_MEM" "bp_reg_sync")))
                                   (mv-nth 0 (ts-machine-rise prior (list rst rx))))
                  (svex-eval (if writep (ts-row-expected-write plane) (ts-row-expected-read plane))
                             (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock
                                   (name (ts-row-state-path plane (if writep "ram_MEM" "bp_reg_sync"))))
                         (:instance ts-fitted-low-row-memory-write (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-fitted-high-row-memory-write (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-fitted-low-row-memory-read (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-fitted-high-row-memory-read (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-row-storage-form-pair member-equal (:e member-equal)
                                       car-cons cdr-cons) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
