; Decode the two named physical scratch address buses into logical rows.
; The sparse association list in this proof contains only writes sampled at
; the pins, newest first. All reads use that list and arbitrary initial RAM.
(in-package "SV")

(include-book "native-scratch-addressed-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s14-scratch-vector-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(defun s14-scratch-logical-address-term (bank writep)
 (let* ((row (s14-native-scratch-row bank)) (aw (len (nth (if writep 5 4) row)))
        (raw (str::downcase-string (symbol-name bank))))
  (svex-rewrite-top (m5d-kv-pre-word (concatenate 'string raw (if writep "_wa" "_ra")) aw))))

(defun s14-scratch-logical-port-address (bank writep prior rx)
 (svex-eval (s14-scratch-logical-address-term bank writep) (s14-public-native-base 1 rx prior)))

(local (defthmd s14-scratch-concat-low-zeros
 (implies (and (natp x) (or (equal shift 4) (equal shift 5)))
  (equal (4vec-concat shift 0 x) (* (expt 2 shift) x)))
 :hints (("Goal" :in-theory (enable 4vec-concat logapp ash loghead 4vec-p)))))

(local (defthmd s14-scratch-constant-concat-eval
 (implies (natp w) (equal (svex-eval (svex-call 'concat (list w 0 x)) env) (4vec-concat w 0 (svex-eval x env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-read-logical-pre-base
 (let ((slot (s14-scratch-logical-port-address bank nil prior rx)))
  (implies (s14-scratch-logical-rowp w slot)
   (equal (s14-scratch-sampled-read-address bank w prior rx) (s14-scratch-row-base w slot))))
 :hints (("Goal" :in-theory (e/d (s14-scratch-sampled-read-address s14-scratch-read-labelled-base
    s14-scratch-logical-port-address s14-scratch-logical-address-term s14-scratch-row-base
    s14-scratch-logical-rowp s14-scratch-constant-concat-eval s14-scratch-concat-low-zeros svex-rewrite-top-correct)
    (svex-eval m5d-kv-pre-word svex-call s14-native-scratch-row s14-public-native-base 4vec-concat)) :do-not-induct t))))

(local (defthmd s14-scratch-write-logical-pre-base
 (let ((slot (s14-scratch-logical-port-address bank t prior rx)))
  (implies (s14-scratch-logical-rowp w slot)
   (equal (s14-scratch-write-physical-address bank w prior rx) (s14-scratch-row-base w slot))))
 :hints (("Goal" :in-theory (e/d (s14-scratch-write-physical-address s14-native-scratch-labelled-base
    s14-scratch-logical-port-address s14-scratch-logical-address-term s14-scratch-row-base
    s14-scratch-logical-rowp s14-scratch-constant-concat-eval s14-scratch-concat-low-zeros svex-rewrite-top-correct)
    (svex-eval m5d-kv-pre-word svex-call s14-native-scratch-row s14-public-native-base 4vec-concat)) :do-not-induct t))))

(defun s14-scratch-stored-row (bank slot physical)
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)))
 (s14-scratch-visible-word bank w (cadddr row) t (s14-scratch-row-base w slot) physical)))

(defun s14-scratch-fetched-word (bank physical)
 (let ((row (assoc-eq bank acl2::*s14-scratch-layout*)))
  (s14-scratch-visible-word bank (caddr row) (cadddr row) nil 0 physical)))

(defun s14-scratch-word-port (bank physical rx)
 (list (s14-scratch-write-physical-enable bank physical rx) (s14-scratch-sampled-read-enable bank physical rx)
       (s14-scratch-logical-port-address bank t physical rx) (s14-scratch-logical-port-address bank nil physical rx)
       (s14-scratch-logical-write-word bank (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)) physical rx)))

(defun s14-scratch-port-typedp (w port)
 (and (bitp (car port)) (bitp (cadr port))
      (or (equal (car port) 0) (s14-scratch-logical-rowp w (caddr port)))
      (or (equal (cadr port) 0) (s14-scratch-logical-rowp w (cadddr port)))))

(defun s14-scratch-logical-store (probe prevalue port)
 (if (and (equal (car port) 1) (equal probe (caddr port))) (nth 4 port) prevalue))

(defthmd s14-native-ordinary-scratch-ports-execute-one-synchronous-word-memory-clock
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row))
        (port (s14-scratch-word-port bank prior rx)) (high (s14-public-native-high prior 1 rx)))
  (implies (and row (bitp rx) (s14-scratch-port-typedp w port) (s14-scratch-logical-rowp w probe))
   (and (equal (s14-scratch-stored-row bank probe high) (s14-scratch-logical-store probe (s14-scratch-stored-row bank probe prior) port))
        (equal (s14-scratch-fetched-word bank high)
            (if (equal (cadr port) 1) (s14-scratch-stored-row bank (cadddr port) prior) (s14-scratch-fetched-word bank prior))))))
 :hints (("Goal" :use ((:instance s14-all-fourteen-native-scratch-memories-write-the-selected-word-and-preserve-every-other-row (slot (s14-scratch-logical-port-address bank t prior rx)))
   s14-every-fitted-scratch-registered-word-captures-the-addressed-prior-word-or-frames
   (:instance s14-scratch-read-logical-pre-base (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
   (:instance s14-scratch-write-logical-pre-base (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
 :in-theory (union-theories '(s14-scratch-stored-row s14-scratch-fetched-word s14-scratch-logical-store s14-scratch-word-port
    s14-scratch-port-typedp bitp nth car-cons cdr-cons (:e nth) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-overlay-word (bank slot initial writes)
 (let ((x (assoc-equal slot writes))) (if x (cdr x) (s14-scratch-stored-row bank slot initial))))

(defun s14-scratch-overlay-store (writes port)
 (if (eql (car port) 1) (acons (caddr port) (nth 4 port) writes) writes))

(defun s14-scratch-overlay-next-q (bank initial writes q port)
 (if (equal (cadr port) 1) (s14-scratch-overlay-word bank (cadddr port) initial writes) q))

(local (defthmd s14-scratch-overlay-probe-after-store
 (equal (s14-scratch-overlay-word bank slot initial (s14-scratch-overlay-store writes port))
        (s14-scratch-logical-store slot (s14-scratch-overlay-word bank slot initial writes) port))
 :hints (("Goal" :in-theory (e/d (s14-scratch-overlay-word s14-scratch-overlay-store s14-scratch-logical-store assoc-equal)
        (s14-scratch-stored-row))))))

(acl2::defun-sk s14-scratch-overlay-agrees (bank physical initial writes)
 (forall row (implies (s14-scratch-logical-rowp (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) row)
  (equal (s14-scratch-stored-row bank row physical) (s14-scratch-overlay-word bank row initial writes)))))

(in-theory (disable s14-scratch-overlay-agrees s14-scratch-overlay-agrees-necc))

(local (defthmd s14-scratch-initial-empty-overlay-agrees
 (s14-scratch-overlay-agrees bank physical physical nil)
 :hints (("Goal" :in-theory (e/d (s14-scratch-overlay-agrees s14-scratch-overlay-word) (s14-scratch-stored-row s14-scratch-logical-rowp))))))

(local (defthmd s14-scratch-each-live-row-agrees-after-the-edge
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)) (port (s14-scratch-word-port bank prior rx)))
  (implies (and row (bitp rx) (s14-scratch-port-typedp w port) (s14-scratch-logical-rowp w probe)
                (s14-scratch-overlay-agrees bank prior initial writes))
   (equal (s14-scratch-stored-row bank probe (s14-public-native-high prior 1 rx))
          (s14-scratch-overlay-word bank probe initial (s14-scratch-overlay-store writes port)))))
 :hints (("Goal" :use (s14-native-ordinary-scratch-ports-execute-one-synchronous-word-memory-clock
          (:instance s14-scratch-overlay-agrees-necc (physical prior) (row probe)))
 :in-theory (union-theories '(s14-scratch-overlay-probe-after-store) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-native-clock-preserves-memory-overlay
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)) (port (s14-scratch-word-port bank prior rx)))
  (implies (and row (bitp rx) (s14-scratch-port-typedp w port) (s14-scratch-overlay-agrees bank prior initial writes))
    (s14-scratch-overlay-agrees bank (s14-public-native-high prior 1 rx) initial (s14-scratch-overlay-store writes port))))
 :hints (("Goal" :expand ((s14-scratch-overlay-agrees bank (s14-public-native-high prior 1 rx) initial
                                  (s14-scratch-overlay-store writes (s14-scratch-word-port bank prior rx))))
 :use ((:instance s14-scratch-each-live-row-agrees-after-the-edge
   (probe (s14-scratch-overlay-agrees-witness bank (s14-public-native-high prior 1 rx) initial
      (s14-scratch-overlay-store writes (s14-scratch-word-port bank prior rx))))))
 :in-theory (theory 'minimal-theory) :do-not-induct t))))

(local (defthmd s14-scratch-bank-supports-row-zero
 (implies (assoc-eq bank acl2::*s14-scratch-layout*) (s14-scratch-logical-rowp (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) 0))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e equal) (:e s14-scratch-logical-rowp)) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-native-clock-uses-prior-overlay-for-reads
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)) (port (s14-scratch-word-port bank prior rx)))
  (implies (and row (bitp rx) (s14-scratch-port-typedp w port) (s14-scratch-overlay-agrees bank prior initial writes))
   (equal (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx))
       (s14-scratch-overlay-next-q bank initial writes (s14-scratch-fetched-word bank prior) port))))
 :hints (("Goal" :use ((:instance s14-native-ordinary-scratch-ports-execute-one-synchronous-word-memory-clock
                        (probe 0))
         (:instance s14-scratch-overlay-agrees-necc (physical prior) (row (cadddr (s14-scratch-word-port bank prior rx)))))
 :in-theory (union-theories '(s14-scratch-overlay-next-q s14-scratch-port-typedp
      s14-scratch-bank-supports-row-zero) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-scratch-word-run (bank prior samples)
 (if (endp samples) (cons nil prior)
  (let* ((p (car samples)) (port (s14-scratch-word-port bank prior (cadr p)))
         (high (s14-public-native-high prior (car p) (cadr p)))
         (tail (s14-scratch-word-run bank high (cdr samples))))
   (cons (cons port (car tail)) (cdr tail)))))

(defun s14-scratch-word-ports-typedp (w ports)
 (if (endp ports) t (and (s14-scratch-port-typedp w (car ports)) (s14-scratch-word-ports-typedp w (cdr ports)))))

(defun s14-scratch-run-overlay (bank initial writes q ports)
 (if (endp ports) (cons writes q)
  (s14-scratch-run-overlay bank initial (s14-scratch-overlay-store writes (car ports))
       (s14-scratch-overlay-next-q bank initial writes q (car ports)) (cdr ports))))

(defun s14-scratch-synchronise-overlay (bank prior initial writes q samples)
 (if (endp samples) (list prior writes q)
   (let* ((p (car samples)) (port (s14-scratch-word-port bank prior (cadr p))))
     (s14-scratch-synchronise-overlay bank (s14-public-native-high prior (car p) (cadr p)) initial
        (s14-scratch-overlay-store writes port) (s14-scratch-overlay-next-q bank initial writes q port) (cdr samples)))))

(local (defthmd s14-scratch-inputs-sufficient-by-native-induction
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row))
       (run (s14-scratch-word-run bank prior samples)) (spec (s14-scratch-run-overlay bank initial writes q (car run))))
  (implies (and row (s14-scratch-operating-samples samples) (s14-scratch-word-ports-typedp w (car run))
                (s14-scratch-overlay-agrees bank prior initial writes) (equal q (s14-scratch-fetched-word bank prior)))
   (and (s14-scratch-overlay-agrees bank (cdr run) initial (car spec))
        (equal (s14-scratch-fetched-word bank (cdr run)) (cdr spec)))))
 :hints (("Goal" :induct (s14-scratch-synchronise-overlay bank prior initial writes q samples)
 :in-theory (union-theories '(s14-scratch-synchronise-overlay s14-scratch-word-run s14-scratch-run-overlay
  s14-scratch-operating-samples s14-scratch-word-ports-typedp s14-scratch-native-clock-preserves-memory-overlay
  s14-scratch-native-clock-uses-prior-overlay-for-reads car-cons cdr-cons endp) (theory 'minimal-theory))))))

(defthmd s14-the-entire-ordinary-scratch-history-is-determined-by-its-physical-ports-and-initial-words
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)) (run (s14-scratch-word-run bank prior samples))
        (spec (s14-scratch-run-overlay bank prior nil (s14-scratch-fetched-word bank prior) (car run))))
 (implies (and row (s14-scratch-operating-samples samples) (s14-scratch-word-ports-typedp w (car run))
               (s14-scratch-logical-rowp w probe))
  (and (equal (s14-scratch-stored-row bank probe (cdr run)) (s14-scratch-overlay-word bank probe prior (car spec)))
       (equal (s14-scratch-fetched-word bank (cdr run)) (cdr spec)))))
 :hints (("Goal" :use ((:instance s14-scratch-inputs-sufficient-by-native-induction
      (initial prior) (writes nil) (q (s14-scratch-fetched-word bank prior)))
   (:instance s14-scratch-overlay-agrees-necc (initial prior) (row probe) (physical (cdr (s14-scratch-word-run bank prior samples)))
    (writes (car (s14-scratch-run-overlay bank prior nil (s14-scratch-fetched-word bank prior)
                    (car (s14-scratch-word-run bank prior samples)))))))
 :in-theory (union-theories '(s14-scratch-initial-empty-overlay-agrees) (theory 'minimal-theory)) :do-not-induct t)))
