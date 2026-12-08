(in-package "SV")

(include-book "source-observed-accesses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "service-mode/service-mode" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s260-mode-locals () (append *s14-mode-state-wires* (strip-cars *s14-mode-free-wires*)))
(defund s260-mode-input-paths ()
  (append *s14-mode-state-wires* '("rst_n" "rx_index" "opcode" "low_byte" "high_byte" "checksum" "rx_valid" "rx_byte")
          (s260-core-port-paths '("fault" "pc" "age" "ii" "jj" "kk" "ell" "pos" "last_q"
                        "div_ready" "div_valid" "div_fault" "root_ready" "root_valid" "root_fault" "exp_valid" "exp_fault" "exp_range"))
          '("tx_index" "tx_ready")))
(defund s260-mode-output-paths ()
  '("append_ok" "start" "clear" "respond" "done" ("core" . "live") ("core" . "issue")
    ("core" . "store") "tape_read" ("tape_ram" . "CEA")))

(defund s260-mode-free-paths () (nthcdr 4 (s260-mode-input-paths)))
(defun s260-pack-fields (fields vals)
  (if (endp fields) 0 (logapp (cadar fields) (car vals) (s260-pack-fields (cdr fields) (cdr vals)))))
(defun s260-field-words-okp (fields vals)
  (if (endp fields) (null vals)
    (and (natp (cadar fields)) (unsigned-byte-p (cadar fields) (car vals)) (consp vals)
         (s260-field-words-okp (cdr fields) (cdr vals)))))
(defthmd s260-typed-mode-cut-is-the-measured-list
  (implies (s260-field-words-okp fields vals)
    (equal (s14-mode-cut fields (s260-pack-fields fields vals)) (pairlis$ (strip-cars fields) vals)))
  :hints (("Goal" :induct (s260-pack-fields fields vals) :in-theory (enable s260-pack-fields s260-field-words-okp s14-mode-cut))))
(defund s260-mode-word (pre) (s260-pack-fields *s14-mode-free-wires* (s260-port-values (s260-mode-free-paths) pre)))
(defund s260-mode-observed-state (pre) (s260-port-values *s14-mode-state-wires* pre))
(defthmd s260-checked-mode-equations
  (and (s260-projected-successor-okp *s14-mode-state-wires* (s260-mode-input-paths) (s260-mode-locals)
                                      (take 4 *s14-mode-equations*) (s260-instrumented-ports) (car (s260-machine)))
       (s260-projected-circuit-okp (s260-mode-output-paths) (s260-mode-input-paths) (s260-mode-locals)
                                    (nthcdr 5 *s14-mode-equations*) (s260-instrumented-ports) '(("clk" . 0))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-mode-input-paths) (:e s260-mode-locals) (:e s260-mode-output-paths)
                   (:e s260-projected-successor-okp) (:e s260-projected-circuit-okp) (:e s260-instrumented-ports)
                   (:e s260-machine) (:e take) (:e nthcdr) (:e car)) (theory 'minimal-theory)))))
(defthmd s260-mode-registers-and-gates
  (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
    (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed))
         (env (pairlis$ (s260-mode-locals) (s260-port-values (s260-mode-input-paths) pre))))
      (and (equal (s260-mode-observed-state post) (svexlist-eval (take 4 *s14-mode-equations*) env))
           (equal (s260-port-values (s260-mode-output-paths) pre) (svexlist-eval (nthcdr 5 *s14-mode-equations*) env)))))
  :hints (("Goal" :use (s260-checked-mode-equations
             (:instance s260-instrumented-register-ports (outputs *s14-mode-state-wires*) (inputs (s260-mode-input-paths))
                   (locals (s260-mode-locals)) (exprs (take 4 *s14-mode-equations*)))
             (:instance s260-instrumented-combinational-ports (outputs (s260-mode-output-paths)) (inputs (s260-mode-input-paths))
                   (locals (s260-mode-locals)) (exprs (nthcdr 5 *s14-mode-equations*))))
           :in-theory (union-theories '(s260-mode-observed-state) (theory 'minimal-theory)))))
(defthmd s260-mode-env-on-observed-ports
  (equal (pairlis$ (s260-mode-locals) (s260-port-values (s260-mode-input-paths) pre))
         (append (pairlis$ *s14-mode-state-wires* (s260-mode-observed-state pre))
                 (pairlis$ (strip-cars *s14-mode-free-wires*) (s260-port-values (s260-mode-free-paths) pre))))
  :hints (("Goal" :in-theory (union-theories '(s260-mode-observed-state (:e s260-mode-free-paths) (:e s260-mode-input-paths)
               (:e s260-mode-locals) s260-port-values pairlis$ (:e strip-cars) binary-append car-cons cdr-cons
               (:e car) (:e cdr) (:e consp) endp atom) (theory 'minimal-theory)))))
(defthmd s260-port-eval-take
  (implies (and (natp n) (<= n (len xs)))
    (equal (svexlist-eval (take n xs) env) (take n (svexlist-eval xs env))))
  :hints (("Goal" :induct (take n xs) :in-theory (enable take svexlist-eval))))
(defthmd s260-port-eval-nthcdr
  (equal (svexlist-eval (nthcdr n xs) env) (nthcdr n (svexlist-eval xs env)))
  :hints (("Goal" :induct (nthcdr n xs) :in-theory (enable nthcdr svexlist-eval))))
(defthmd s260-mode-row-on-typed-ports
  (implies (s260-field-words-okp *s14-mode-free-wires* (s260-port-values (s260-mode-free-paths) pre))
    (let ((env (pairlis$ (s260-mode-locals) (s260-port-values (s260-mode-input-paths) pre)))
          (row (s14-mode-row (s260-mode-observed-state pre) (s260-mode-word pre))))
      (and (equal (take 4 row) (svexlist-eval (take 4 *s14-mode-equations*) env))
           (equal (nthcdr 5 row) (svexlist-eval (nthcdr 5 *s14-mode-equations*) env)))))
  :hints (("Goal" :use (s260-mode-env-on-observed-ports
                  (:instance s260-port-eval-take (n 4) (xs *s14-mode-equations*)
                         (env (pairlis$ (s260-mode-locals) (s260-port-values (s260-mode-input-paths) pre))))
                  (:instance s260-port-eval-nthcdr (n 5) (xs *s14-mode-equations*)
                         (env (pairlis$ (s260-mode-locals) (s260-port-values (s260-mode-input-paths) pre)))))
           :in-theory (union-theories '(s14-mode-row return-last s260-mode-word s260-typed-mode-cut-is-the-measured-list
                 (:e natp) (:e len) (:e <)) (theory 'minimal-theory)))))

(defund s260-service-mode-edge-p (old next gates)
  (b* (((list app start clear reply done live issue store tape-read tape-write) gates)
       ((list busy sending length cached) old))
    (and (s14-mode-valid next)
         (implies (eql sending 1) (equal gates '(0 0 0 0 0 0 0 0 0 0)))
         (implies (eql clear 1)
                  (and (equal next '(0 1 0 0))
                       (equal (list start app done live issue store tape-read tape-write) '(0 0 0 0 0 0 0 0))))
         (implies (eql done 1)
                  (and (eql busy 1) (eql start 0) (eql reply 1) (equal next (list 0 1 (1+ length) length))))
         (implies (eql start 1)
                  (and (eql sending 0) (eql busy 0) (eql reply 0) (equal next (list 1 0 length cached)))))))
(defthmd s260-concrete-mode-row
  (let ((row (list nb ns nl nc packet app start clear reply done live issue store tape-read tape-write)))
    (implies (s14-mode-checks old word row)
             (s260-service-mode-edge-p old (take 4 row) (nthcdr 5 row))))
  :hints (("Goal" :in-theory (union-theories '(s14-mode-checks s260-service-mode-edge-p take nthcdr
             (:e zp) (:e binary-+) (:e consp) cons-equal car-cons cdr-cons endp atom) (theory 'minimal-theory))
           :do-not-induct t)))
(defthmd s260-nth-zero (equal (nth 0 x) (car x)))
(defthmd s260-take-zero (equal (take 0 x) nil))
(defthmd s260-positive-nth
  (implies (not (zp n)) (equal (nth n x) (nth (1- n) (cdr x))))
  :hints (("Goal" :expand ((nth n x)) :cases ((consp x)))))
(defthmd s260-positive-take
  (implies (not (zp n)) (equal (take n x) (cons (car x) (take (1- n) (cdr x)))))
  :hints (("Goal" :expand ((take n x)))))


(defthmd s260-fifteen-words-form-a-row
  (implies (and (true-listp row) (equal (len row) 15))
           (equal (list (nth 0 row) (nth 1 row) (nth 2 row) (nth 3 row) (nth 4 row) (nth 5 row) (nth 6 row) (nth 7 row) (nth 8 row) (nth 9 row) (nth 10 row) (nth 11 row) (nth 12 row) (nth 13 row) (nth 14 row)) row))
  :hints (("Goal" :use ((:instance acl2::take-of-len-free (acl2::len 15) (acl2::x row)))
           :in-theory (union-theories '(acl2::list-fix-when-true-listp s260-positive-nth s260-positive-take s260-nth-zero s260-take-zero endp atom (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-mode-checks-on-valid-row
  (implies (and (s14-mode-checks old word row) (true-listp row) (equal (len row) 15))
           (s260-service-mode-edge-p old (take 4 row) (nthcdr 5 row)))
  :hints (("Goal" :use (s260-fifteen-words-form-a-row (:instance s260-concrete-mode-row
                (nb (nth 0 row)) (ns (nth 1 row)) (nl (nth 2 row)) (nc (nth 3 row)) (packet (nth 4 row)) (app (nth 5 row)) (start (nth 6 row)) (clear (nth 7 row)) (reply (nth 8 row)) (done (nth 9 row)) (live (nth 10 row)) (issue (nth 11 row)) (store (nth 12 row)) (tape-read (nth 13 row)) (tape-write (nth 14 row))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-actual-mode-fields-shape
  (equal (s260-mode-observed-state pre)
         (list (s260-pin "busy" pre) (s260-pin "sending" pre) (s260-pin "length" pre) (s260-pin "cached" pre)))
  :hints (("Goal" :in-theory (enable s260-mode-observed-state s260-pin s260-port-values))))
(defthmd s260-mode-row-length-and-type
  (and (true-listp (s14-mode-row old word)) (equal (len (s14-mode-row old word)) 15))
  :hints (("Goal" :in-theory (enable s14-mode-row))))
(defthmd s260-measured-mode-registers-refine-release
  (implies (and (s14-mode-valid (s260-mode-observed-state pre))
                (s260-field-words-okp *s14-mode-free-wires* (s260-port-values (s260-mode-free-paths) pre)))
    (s260-service-mode-edge-p (s260-mode-observed-state pre)
           (take 4 (s14-mode-row (s260-mode-observed-state pre) (s260-mode-word pre)))
           (nthcdr 5 (s14-mode-row (s260-mode-observed-state pre) (s260-mode-word pre)))))
  :hints (("Goal" :use (s260-actual-mode-fields-shape
                (:instance s14-connected-service-modes-one-clock (busy (s260-pin "busy" pre)) (sending (s260-pin "sending" pre))
                     (length (s260-pin "length" pre)) (cached (s260-pin "cached" pre)) (word (s260-mode-word pre)))
                (:instance s260-mode-row-length-and-type (old (s260-mode-observed-state pre)) (word (s260-mode-word pre)))
                (:instance s260-mode-checks-on-valid-row (old (s260-mode-observed-state pre)) (word (s260-mode-word pre))
                         (row (s14-mode-row (s260-mode-observed-state pre) (s260-mode-word pre)))))
           :in-theory (union-theories '(s260-mode-word (:type-prescription s260-pack-fields)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-service-mode-step-preserves-command-exclusion-and-tape-bounds
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (s14-mode-valid (s260-mode-observed-state pre))
                  (s260-field-words-okp *s14-mode-free-wires* (s260-port-values (s260-mode-free-paths) pre)))
             (s260-service-mode-edge-p (s260-mode-observed-state pre) (s260-mode-observed-state post)
                                         (s260-port-values (s260-mode-output-paths) pre))))
  :hints (("Goal" :use (s260-mode-registers-and-gates
                (:instance s260-measured-mode-registers-refine-release (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                (:instance s260-mode-row-on-typed-ports (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
