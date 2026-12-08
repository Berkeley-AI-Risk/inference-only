(in-package "SV")
(include-book "source-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s260-tape-outputs (group)
  (if (eq group :done) '("done")
    '(("tape_ram" . "CEA") ("tape_ram" . "ADA") ("tape_ram" . "DI") "clear")))
(defund s260-tape-inputs (group)
  (if (eq group :done)
      '("rst_n" "busy" "clear" ("core" . "fault") ("core" . "op") ("core" . "age")
        ("core" . "pc") ("core" . "ii") ("core" . "ni"))
    *s260-rtl-tape-write-inputs*))
(defund s260-tape-locals (group)
  (if (eq group :done) *s260-rtl-core-done-inputs* *s260-rtl-tape-write-inputs*))
(defund s260-tape-expressions (group)
  (if (eq group :done) (list *s260-rtl-core-done-eq*) *s260-rtl-tape-write-eqs*))
(defund s260-tape-group-okp (group table)
  (s260-projected-circuit-okp
   (s260-tape-outputs group) (s260-tape-inputs group) (s260-tape-locals group)
   (s260-tape-expressions group) table '(("clk" . 0))))
(defund s260-tape-group-holds (group pre)
  (equal (s260-port-values (s260-tape-outputs group) pre)
         (svexlist-eval (s260-tape-expressions group)
                        (pairlis$ (s260-tape-locals group)
                                  (s260-port-values (s260-tape-inputs group) pre)))))
(defthmd s260-tape-group-proof
  (implies (and (s260-tape-group-okp group table)
                (s260-binding-agrees-p '(("clk" . 0)) env))
           (s260-tape-group-holds group (svex-alist-eval table env)))
  :hints (("Goal" :use ((:instance s260-projected-circuit-denotes
           (outputs (s260-tape-outputs group)) (inputs (s260-tape-inputs group))
           (locals (s260-tape-locals group)) (exprs (s260-tape-expressions group))
           (pins '(("clk" . 0)))))
          :in-theory (union-theories '(s260-tape-group-okp s260-tape-group-holds)
                                     (theory 'minimal-theory)))))
(defthmd s260-certified-tape-contact-equations
  (and (s260-tape-group-okp :write (cadr (s260-machine)))
       (s260-tape-group-okp :done (cadr (s260-machine))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e cdr)
                                               (:e s260-tape-group-okp))
                                              (theory 'minimal-theory)))))
(defthmd s260-tape-before-rise
  (let ((pre (mv-nth 1 (s260-service-half-clock prior 0 rst rx fixed))))
    (and (s260-tape-group-holds :write pre)
         (s260-tape-group-holds :done pre)))
  :hints (("Goal" :use (s260-certified-tape-contact-equations s260-driving-low-clock
             (:instance s260-tape-group-proof (group :write) (table (cadr (s260-machine)))
                       (env (s260-driving-env prior 0 rst rx fixed)))
             (:instance s260-tape-group-proof (group :done) (table (cadr (s260-machine)))
                       (env (s260-driving-env prior 0 rst rx fixed))))
           :in-theory (union-theories '(s260-half-from-driving-env mv-nth (:e zp)
                                        car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-tape-contacts-p (pre)
  (and (s260-tape-group-holds :write pre) (s260-tape-group-holds :done pre)))
(defthm stories260k-rtl-tape-and-completion-equations-hold-on-the-service-edge
  (s260-tape-contacts-p (mv-nth 1 (s260-service-rise prior pins fixed)))
  :hints (("Goal" :use ((:instance s260-tape-before-rise (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-tape-contacts-p s260-service-rise s260-half-shape
                           mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defun s260-every-tape-contact-p (trace)
  (if (endp trace) t
    (and (s260-tape-contacts-p (caar trace)) (s260-every-tape-contact-p (cdr trace)))))
(defthm stories260k-rtl-tape-and-completion-equations-hold-on-every-service-edge
  (s260-every-tape-contact-p (s260-source-trace pins prior fixed))
  :hints (("Goal" :induct (s260-source-trace pins prior fixed)
           :in-theory (union-theories '(s260-source-trace s260-every-tape-contact-p
                       endp car-cons cdr-cons
                       stories260k-rtl-tape-and-completion-equations-hold-on-the-service-edge)
                       (theory 'minimal-theory)))))

(defund s260-expected-tape-write (vals)
  (b* (((list idx op low high checksum valid byte rst sending busy done length winner) vals))
    (let* ((token (+ low (* 256 (loghead 4 high))))
           (packet (and (equal rst 1) (equal valid 1) (equal sending 0)
                        (equal idx 4) (equal checksum byte) (equal high (loghead 4 high))))
           (appendp (and packet (equal busy 0) (equal op 0) (< token 512) (< length 128)))
           (clearp (and packet (equal op 2) (equal token 0))))
      (list (if (or appendp (equal done 1)) 1 0) (* 8 length)
            (if (equal done 1) winner (loghead 9 token)) (if clearp 1 0)))))

(defthmd s260-tape-write-on-a-binary-tuple
  (let ((vals (list idx op low high checksum valid byte rst sending busy done length winner)))
    (implies (s260-binary-fields-p '(3 8 8 8 8 1 8 1 1 1 1 8 9) vals)
      (equal (svexlist-eval *s260-rtl-tape-write-eqs* (pairlis$ *s260-rtl-tape-write-inputs* vals))
             (s260-expected-tape-write vals))))
  :hints (("Goal" :use (stories260k-rtl-tape-write-pins-follow-append-or-completion)
           :in-theory (union-theories '(s260-binary-fields-p s260-expected-tape-write
                  s260-rtl-tape-write-pins
                  bitp unsigned-byte-p integer-range-p (:e expt)
                  car-cons cdr-cons endp (:e endp) (:e atom) (:e consp) (:e null)
                  (:e svexlist-eval) return-last)
                  (theory 'minimal-theory)))))

(defthmd s260-tape-write-on-binary-fields
  (implies (s260-binary-fields-p '(3 8 8 8 8 1 8 1 1 1 1 8 9) vals)
    (equal (svexlist-eval *s260-rtl-tape-write-eqs* (pairlis$ *s260-rtl-tape-write-inputs* vals))
           (s260-expected-tape-write vals)))
  :hints (("Goal" :use ((:instance s260-tape-write-on-a-binary-tuple
                 (idx (nth 0 vals)) (op (nth 1 vals)) (low (nth 2 vals))
                 (high (nth 3 vals)) (checksum (nth 4 vals)) (valid (nth 5 vals))
                 (byte (nth 6 vals)) (rst (nth 7 vals)) (sending (nth 8 vals))
                 (busy (nth 9 vals)) (done (nth 10 vals)) (length (nth 11 vals))
                 (winner (nth 12 vals))))
           :in-theory (union-theories '(s260-binary-fields-p nth (:e zp) (:e binary-+)
                      car-cons cdr-cons acl2::car-cdr-elim endp (:e endp) (:e null))
                      (theory 'minimal-theory)))))

(defthmd s260-tape-write-snapshot-law
  (let ((vals (s260-port-values (s260-tape-inputs :write) pre)))
    (implies (and (s260-tape-group-holds :write pre)
                  (s260-binary-fields-p '(3 8 8 8 8 1 8 1 1 1 1 8 9) vals))
             (equal (s260-port-values (s260-tape-outputs :write) pre)
                    (s260-expected-tape-write vals))))
  :hints (("Goal" :use ((:instance s260-tape-write-on-binary-fields
                            (vals (s260-port-values (s260-tape-inputs :write) pre))))
           :in-theory (union-theories '(s260-tape-group-holds (:e s260-tape-locals)
                      (:e s260-tape-expressions)) (theory 'minimal-theory)))))

(defund s260-expected-tape-done (vals)
  (b* (((list rst busy cancel fault op age pc ii ni) vals))
    (list (if (and (equal rst 1) (equal busy 1) (equal cancel 0) (equal fault 0)
                   (equal pc 103) (equal (+ ii 1) ni)
                   (equal age (if (or (equal op 9) (equal op 11)) 127 7)))
              1 0))))

(defthmd s260-tape-done-on-a-binary-tuple
  (let ((vals (list rst busy cancel fault op age pc ii ni)))
    (implies (s260-binary-fields-p '(1 1 1 1 4 7 8 10 10) vals)
      (equal (svexlist-eval (list *s260-rtl-core-done-eq*) (pairlis$ *s260-rtl-core-done-inputs* vals))
             (s260-expected-tape-done vals))))
  :hints (("Goal" :use (stories260k-rtl-reset-or-clear-suppresses-core-done)
           :in-theory (union-theories '(s260-binary-fields-p s260-expected-tape-done
                  s260-rtl-core-done svexlist-eval
                  bitp unsigned-byte-p integer-range-p (:e expt)
                  car-cons cdr-cons endp (:e endp) (:e atom) (:e consp) (:e null)
                  (:e svexlist-eval) return-last)
                  (theory 'minimal-theory)))))

(defthmd s260-tape-done-on-binary-fields
  (implies (s260-binary-fields-p '(1 1 1 1 4 7 8 10 10) vals)
    (equal (svexlist-eval (list *s260-rtl-core-done-eq*) (pairlis$ *s260-rtl-core-done-inputs* vals))
           (s260-expected-tape-done vals)))
  :hints (("Goal" :use ((:instance s260-tape-done-on-a-binary-tuple
                 (rst (nth 0 vals)) (busy (nth 1 vals)) (cancel (nth 2 vals))
                 (fault (nth 3 vals)) (op (nth 4 vals)) (age (nth 5 vals))
                 (pc (nth 6 vals)) (ii (nth 7 vals)) (ni (nth 8 vals))))
           :in-theory (union-theories '(s260-binary-fields-p nth (:e zp) (:e binary-+)
                      car-cons cdr-cons acl2::car-cdr-elim endp (:e endp) (:e null))
                      (theory 'minimal-theory)))))

(defthmd s260-tape-done-snapshot-law
  (let ((vals (s260-port-values (s260-tape-inputs :done) pre)))
    (implies (and (s260-tape-group-holds :done pre)
                  (s260-binary-fields-p '(1 1 1 1 4 7 8 10 10) vals))
             (equal (s260-port-values (s260-tape-outputs :done) pre)
                    (s260-expected-tape-done vals))))
  :hints (("Goal" :use ((:instance s260-tape-done-on-binary-fields
                            (vals (s260-port-values (s260-tape-inputs :done) pre))))
           :in-theory (union-theories '(s260-tape-group-holds (:e s260-tape-locals)
                      (:e s260-tape-expressions)) (theory 'minimal-theory)))))

(defthm stories260k-rtl-decoded-commands-and-core-completion-determine-tape-pins
  (let* ((pre (mv-nth 1 (s260-service-rise prior pins fixed)))
         (commands (s260-port-values (s260-tape-inputs :write) pre))
         (control (s260-port-values (s260-tape-inputs :done) pre)))
    (and (implies (s260-binary-fields-p '(3 8 8 8 8 1 8 1 1 1 1 8 9) commands)
             (equal (s260-port-values (s260-tape-outputs :write) pre)
                    (s260-expected-tape-write commands)))
         (implies (s260-binary-fields-p '(1 1 1 1 4 7 8 10 10) control)
             (equal (s260-port-values (s260-tape-outputs :done) pre)
                    (s260-expected-tape-done control)))))
  :hints (("Goal" :use (stories260k-rtl-tape-and-completion-equations-hold-on-the-service-edge
                  (:instance s260-tape-write-snapshot-law
                    (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
                  (:instance s260-tape-done-snapshot-law
                    (pre (mv-nth 1 (s260-service-rise prior pins fixed)))))
           :in-theory (union-theories '(s260-tape-contacts-p) (theory 'minimal-theory))))
  :rule-classes nil)
