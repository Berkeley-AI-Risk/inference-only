(in-package "SV")
(include-book "snapshot-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(include-book "snapshot-region-logic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defun s14-snapshot-working-address-groups (pins layouts)
 (if (endp layouts) nil
  (let* ((layout (car layouts)) (w (nth 3 layout)) (read (take w pins)) (r (nthcdr w pins)))
    (acons (car layout) (list read (take w r)) (s14-snapshot-working-address-groups (nthcdr w r) (cdr layouts))))))
(defun s14-snapshot-low-state-vector (word start n)
 (if (zp n) nil
  (cons (svex-call 'partsel (list start 1 (svex-var (make-svar :name word :delay 1))))
        (s14-snapshot-low-state-vector word (1+ (nfix start)) (1- n)))))
(defun s14-snapshot-regional-address-banks ()
 (let* ((scratch (cadr (s14-snapshot-region-pair "core/" acl2::*s14-scratch-addr-cuts*
                 acl2::*s14-scratch-addr-gates* acl2::*s14-scratch-addr-outputs*)))
        (cache (cadr (s14-snapshot-region-pair "core/" acl2::*m5d-kv-cuts* acl2::*m5d-kv-gates* acl2::*m5d-kv-outputs*)))
        (immutable (cadr (s14-snapshot-region-pair "core/" acl2::*s14-rom-address-cuts* acl2::*s14-rom-address-gates*
                                 acl2::*s14-rom-address-outputs*)))
        (exp (cadr (s14-snapshot-region-pair "core/" acl2::*s14-exp-native-cuts* acl2::*s14-exp-native-gates*
                          (take 16 acl2::*s14-exp-native-outputs*)))))
   (append (s14-snapshot-working-address-groups scratch *s14-scratch-fields*)
     (list (list :kc (take 14 (nthcdr 20 cache)) (take 14 (nthcdr 6 cache)))
           (list :vc (take 14 (nthcdr 54 cache)) (take 14 (nthcdr 40 cache)))
           (list :weights (take 14 immutable) nil) (list :rotary (nthcdr 22 immutable) nil)
           (list :exp (nthcdr 4 exp) nil)
           (list :tape (s14-snapshot-low-state-vector "tape_addr" 0 7) (s14-snapshot-low-state-vector "length" 0 8))))))
(defun s14-snapshot-signed-address-pins (pins)
 (if (endp pins) nil
  (let* ((wire (car pins))
         (entry (and (stringp wire) (hons-get wire (cadr (s14-machine-tables)))))
         (term (cond ((bitp wire) wire) (entry (s14-snapshot-lower-term (cdr entry)))
                 (t (er hard? 's14-snapshot-signed-address-pins "Unresolved original fitted address pin ~x0" wire)))))
   (cons term (s14-snapshot-signed-address-pins (cdr pins))))))
(defun s14-snapshot-two-addresses (lane groups)
 (let* ((ports (cdr (assoc-equal (car lane) groups)))
        (read (nth 4 lane)) (write (nth 5 lane))
        (rr (if (and (equal (car lane) :exp) (eql (cadr lane) 4096)) nil (car ports)))
        (rw (cadr ports)))
   (if (and (eql (len read) (len rr)) (eql (len write) (len rw)))
       (list (append (s14-snapshot-signed-address-pins read) (s14-snapshot-signed-address-pins write)) (append rr rw))
     (er hard? 's14-snapshot-two-addresses "Unmatched address widths for ~x0: ~x1" (take 2 lane)
        (list (len read) (len rr) (len write) (len rw))))))
(defun s14-snapshot-all-address-equations (rows groups)
 (if (endp rows) (list nil nil)
  (let ((p (s14-snapshot-two-addresses (car rows) groups)) (tail (s14-snapshot-all-address-equations (cdr rows) groups)))
   (list (append (car p) (car tail)) (append (cadr p) (cadr tail))))))
(defund s14-snapshot-fitted-address-equations ()
 (s14-snapshot-all-address-equations (s14-native-strobe-catalog) (s14-snapshot-regional-address-banks)))
(defund s14-snapshot-fitted-address-miter () (s14-snapshot-region-bad (s14-snapshot-fitted-address-equations)))
(defun s14-snapshot-address-source-masks (vars)
 (if (endp vars) nil
   (let* ((s (car vars)) (widths '((("core" . "pc") . 255) (("core" . "kk") . 7) (("core" . "ell") . 7)
              (("core" . "weight_ii") . 511) (("core" . "weight_jj") . 255) ("tape_addr" . 127)
              (("core" . "token_operand") . 1023) (("core" . "age") . 127)))
        (p (assoc-equal (svar->name s) widths)))
    (if p (acons s (cdr p) (s14-snapshot-address-source-masks (cdr vars))) (s14-snapshot-address-source-masks (cdr vars))))))
(defund s14-snapshot-required-address-inputs ()
 (s14-snapshot-address-source-masks (svex-vars (s14-snapshot-fitted-address-miter))))
(defun s14-snapshot-address-quality (terms)
 (if (endp terms) nil (cons (s14-snapshot-code-bit (car terms)) (s14-snapshot-address-quality (cdr terms)))))
(defund s14-snapshot-authenticated-address-pair ()
 (let ((p (s14-snapshot-fitted-address-equations)))
  (list (s14-snapshot-address-quality (car p)) (s14-snapshot-address-quality (cadr p)))))
(defund s14-snapshot-address-quality-miter ()
 (s14-snapshot-region-bad (s14-snapshot-authenticated-address-pair)))
(defund s14-snapshot-address-quality-types ()
 (s14-snapshot-address-source-masks (svex-vars (s14-snapshot-address-quality-miter))))
(make-event
 (let* ((miter (s14-snapshot-address-quality-miter)) (bools (s14-snapshot-address-quality-types))
        (proof (s14-snapshot-checked-region-certificate miter bools)))
  (value `(defthm s14-all-555-signed-original-address-bits-equal-their-regional-outputs
    (implies (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types))
     (equal (svex-eval (s14-native-pack-bits (car (s14-snapshot-authenticated-address-pair))) env)
            (svex-eval (s14-native-pack-bits (cadr (s14-snapshot-authenticated-address-pair))) env)))
    :rule-classes nil
    :hints (("Goal" :use ((:instance s14-snapshot-checked-packed-regions-are-equal
         (pair (s14-snapshot-authenticated-address-pair)) (bools (s14-snapshot-address-quality-types)) (proof ',proof)))
         :in-theory (union-theories '((:e s14-snapshot-address-quality-types) (:e s14-snapshot-authenticated-address-pair)
           (:e s14-snapshot-region-bad) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)) (theory 'minimal-theory))
         :do-not-induct t))))))
(defun s14-snapshot-layout-address-wires (lanes)
 (if (endp lanes) nil
   (append (nth 4 (car lanes)) (nth 5 (car lanes)) (s14-snapshot-layout-address-wires (cdr lanes)))))
(defun s14-snapshot-address-wires-listed (names table)
 (if (endp names) t
   (and (or (bitp (car names)) (and (stringp (car names)) (hons-get (car names) table)))
        (s14-snapshot-address-wires-listed (cdr names) table))))
(defun s14-snapshot-record-addresses (names pre tail)
 (if (endp names) (4vec-fix tail)
   (4vec-concat 1 (s14-snapshot-observation-bit (s14-probe-bit (car names) pre))
        (s14-snapshot-record-addresses (cdr names) pre tail))))
(local (defthm s14-snapshot-raw-signed-address-alist
 (implies (and (svex-alist-p xs) (hons-assoc-equal name xs))
   (equal (hons-assoc-equal name (svex-alist-eval xs env))
          (cons name (svex-eval (cdr (hons-assoc-equal name xs)) env))))
 :hints (("Goal" :induct (len xs) :in-theory (enable svex-alist-p svex-alist-eval hons-assoc-equal)))))
(local (defthm s14-snapshot-signed-address-type (svex-alist-p (cadr (s14-machine-tables)))))
(local (defthm s14-snapshot-address-low-env
 (equal (svex-alist-eval '(("core_clk" . 0)) env) '(("core_clk" . 0)))
 :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval)))))
(defthmd s14-snapshot-reading-any-signed-pin-uses-the-real-prior-board
 (implies (hons-assoc-equal raw (cadr (s14-machine-tables)))
  (equal (cdr (hons-get raw (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
   (svex-eval (s14-snapshot-lower-term (cdr (hons-get raw (cadr (s14-machine-tables))))) (s14-snapshot-state-env prior rst rx))))
 :hints (("Goal" :in-theory (union-theories '(s14-snapshot-state-env s14-native-half-clock s14-snapshot-lower-term
       s14-snapshot-raw-signed-address-alist s14-snapshot-signed-address-type s14-snapshot-address-low-env
       svex-eval-of-svex-compose svex-rewrite-top-correct acons hons-get car-cons cdr-cons binary-append
       mv-nth (:e mv-nth) (:e zp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not-induct t)))
(local (defthm s14-snapshot-known-address-sample
 (equal (s14-snapshot-observation-bit (if (bitp x) x :unobserved)) (s14-snapshot-observation-bit x))
 :hints (("Goal" :in-theory (enable s14-snapshot-observation-bit)))))
(local (defthm s14-snapshot-scalar-address-probe
 (implies (or (bitp n) (stringp n))
     (equal (s14-snapshot-observation-bit (s14-probe-bit n st))
            (if (bitp n) (s14-snapshot-observation-bit n)
                (s14-snapshot-observation-bit (cdr (hons-get n st))))))
 :hints (("Goal" :expand (s14-probe-bit n st) :in-theory (disable s14-snapshot-observation-bit)))))
(local (defthm s14-snapshot-packed-address-push
 (equal (svex-eval (svex-call 'concat (list 1 x y)) env)
        (4vec-concat 1 (svex-eval x env) (svex-eval y env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))
(local (defthm s14-snapshot-address-literal-known
 (implies (bitp x) (equal (svex-eval x env) x))
 :hints (("Goal" :in-theory (enable bitp svex-eval)))))
(local (defthm s14-snapshot-raw-low-address-assoc
 (implies (hons-assoc-equal raw (cadr (s14-machine-tables)))
  (equal (cdr (hons-assoc-equal raw (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
   (svex-eval (s14-snapshot-lower-term (cdr (hons-assoc-equal raw (cadr (s14-machine-tables))))) (s14-snapshot-state-env prior rst rx))))
 :hints (("Goal" :use s14-snapshot-reading-any-signed-pin-uses-the-real-prior-board
   :in-theory (union-theories '(hons-get) (theory 'minimal-theory))))))
(defthmd s14-snapshot-packed-original-signed-addresses-are-the-observed-chip-bits
 (implies (s14-snapshot-address-wires-listed names (cadr (s14-machine-tables)))
  (equal (svex-eval (s14-native-pack-bits (s14-snapshot-address-quality (s14-snapshot-signed-address-pins names)))
             (s14-snapshot-state-env prior rst rx))
         (s14-snapshot-record-addresses names (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)) 0)))
 :hints (("Goal" :induct (len names)
   :in-theory (union-theories '((:induction len) s14-native-pack-bits s14-snapshot-address-quality s14-snapshot-signed-address-pins
    s14-snapshot-address-wires-listed s14-snapshot-record-addresses s14-snapshot-scalar-address-probe
    s14-snapshot-code-bit-reflects-knownness s14-snapshot-packed-address-push s14-snapshot-address-literal-known
    s14-snapshot-raw-low-address-assoc hons-get car-cons cdr-cons
    (:e 4vec-fix) (:e bitp) (:e equal)) (theory 'minimal-theory)))))
(defund s14-snapshot-original-address-contacts () (s14-snapshot-layout-address-wires (s14-native-strobe-catalog)))
(defund s14-snapshot-predicted-address-word ()
 (s14-native-pack-bits (cadr (s14-snapshot-authenticated-address-pair))))
(local (defthm s14-snapshot-555-are-the-declared-board-contacts
 (and (equal (len (s14-snapshot-original-address-contacts)) 555)
      (s14-snapshot-address-wires-listed (s14-snapshot-original-address-contacts) (cadr (s14-machine-tables)))
      (equal (car (s14-snapshot-authenticated-address-pair))
             (s14-snapshot-address-quality (s14-snapshot-signed-address-pins (s14-snapshot-original-address-contacts)))))))
(defthmd s14-all-555-native-clocked-address-pins-match-independent-regional-address-generation
 (let ((env (s14-snapshot-state-env prior rst rx)))
  (implies (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types))
   (equal (s14-snapshot-record-addresses (s14-snapshot-original-address-contacts)
                (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)) 0)
          (svex-eval (s14-snapshot-predicted-address-word) env))))
 :hints (("Goal" :use ((:instance s14-snapshot-packed-original-signed-addresses-are-the-observed-chip-bits
                  (names (s14-snapshot-original-address-contacts)))
             (:instance s14-all-555-signed-original-address-bits-equal-their-regional-outputs
                  (env (s14-snapshot-state-env prior rst rx))))
     :in-theory (union-theories '(s14-snapshot-555-are-the-declared-board-contacts
            s14-snapshot-predicted-address-word) (theory 'minimal-theory)) :do-not-induct t)))
