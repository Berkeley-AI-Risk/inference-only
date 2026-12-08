(in-package "SV")

(include-book "source-observer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-transmit-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s260-original-port-in-extended-sample
  (implies (svex-lookup key (cadr (s260-machine)))
    (equal (svex-env-lookup key (svex-alist-eval (s260-instrumented-ports) env))
           (svex-env-lookup key (svex-alist-eval (cadr (s260-machine)) env))))
  :hints (("Goal" :in-theory (union-theories (quote (s260-instrumented-ports svex-lookup-of-append svex-env-lookup-of-svex-alist-eval)) (theory (quote minimal-theory))))))
(defthmd s260-pin-in-both-machine-samples
  (implies (svex-lookup (make-svar :name path) (cadr (s260-machine)))
    (b* (((mv next pre post) (s260-service-rise prior pins fixed))
         ((mv next1 pre1 post1) (s260-instrumented-rise prior pins fixed)))
      (and (equal next1 next) (equal (s260-pin path pre1) (s260-pin path pre))
           (equal (s260-pin path post1) (s260-pin path post)))))
  :hints (("Goal" :in-theory (union-theories '(s260-instrumented-rise s260-service-rise s260-half-from-driving-env
               s260-pin s260-original-port-in-extended-sample mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm s260-tx-is-an-original-port
  (if (svex-lookup (make-svar :name "uart_tx") (cadr (s260-machine))) t nil)
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories '((:e svex-lookup) (:e svar) (:e s260-machine) (:e car) (:e cdr))
                                      (theory 'minimal-theory)))))
(defthmd s260-observed-record-reports-physical-tx
  (let ((record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
    (and (true-listp record) (equal (len record) 2)
         (equal (car record) (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))))))
  :hints (("Goal" :in-theory (union-theories '(s260-observe-source-edge mv-nth (:e zp) car-cons cdr-cons true-listp len
                      (:e binary-+) (:e len) (:e consp) (:e true-listp)) (theory 'minimal-theory)))))
(defun s260-record-tx-pins (records)
  (if (endp records) nil (cons (caar records) (s260-record-tx-pins (cdr records)))))
(defun s260-driven-tx-pins (levels)
  (if (endp levels) nil
    (cons (list (cons :uart-tx (s260-pin-word (car levels) 1 nil))) (s260-driven-tx-pins (cdr levels)))))
(defun s260-record-shape-p (records)
  (if (atom records) (null records)
    (and (true-listp (car records)) (equal (len (car records)) 2) (s260-record-shape-p (cdr records)))))
(defthmd s260-authentic-tx-record-history
  (let ((records (s260-observed-trace pins prior fixed edge ghost)))
    (and (s260-record-shape-p records)
         (equal (len records) (len pins))
         (equal (s260-record-tx-pins records)
                (s260-driven-tx-pins (s260-tx-line (s260-source-trace pins prior fixed))))))
  :hints (("Goal" :induct (s260-observed-trace pins prior fixed edge ghost)
           :in-theory (union-theories '(s260-observed-trace s260-source-trace s260-tx-line s260-record-tx-pins s260-record-shape-p
                s260-driven-tx-pins endp len atom car-cons cdr-cons (:e len) (:e consp) (:e endp)) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use (s260-tx-is-an-original-port
                (:instance s260-pin-in-both-machine-samples (pins (car pins)) (path "uart_tx"))
                (:instance s260-observed-record-reports-physical-tx (pre (mv-nth 1 (s260-instrumented-rise prior (car pins) fixed)))
                        (post (mv-nth 2 (s260-instrumented-rise prior (car pins) fixed)))))
           :expand ((s260-observed-trace pins prior fixed edge ghost) (s260-source-trace pins prior fixed) (len pins))
           :in-theory (union-theories '(s260-tx-line s260-record-tx-pins s260-driven-tx-pins s260-record-shape-p
                    endp atom len car-cons cdr-cons (:e consp) (:e endp) (:e len)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-v2-record-carries-the-tx-pad-from-its-own-source-edge
  (let ((records (s260-observed-from-reset history powerup)))
    (and (s260-record-shape-p records) (equal (len records) (1+ (len history)))
         (equal (s260-record-tx-pins records)
                (s260-driven-tx-pins (s260-tx-line (s260-configured-run-from-reset history powerup))))))
  :hints (("Goal" :use ((:instance s260-authentic-tx-record-history (pins (cons '(0 1) history))
                       (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))
                       (fixed (s260-source-configuration)) (edge 0) (ghost nil)))
           :in-theory (union-theories '(s260-observed-from-reset s260-configured-run-from-reset len car-cons cdr-cons (:e consp)) (theory 'minimal-theory))))
  :rule-classes nil)
