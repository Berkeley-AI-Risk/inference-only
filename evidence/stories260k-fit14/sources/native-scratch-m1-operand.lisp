; Join the measured fitted operand and destination addresses at every legal
; original instruction site to the native word memory's live state, then to
; the mathematical value recorded in TP-ARGS. Returned words are width-
; encoded by the physical scratch bank.
(in-package "SV")

(include-book "native-scratch-word-contacts" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "native-scratch-site-geometry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "snapshot-scratch-m1" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s14-scratch-vector-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local (defthmd s14-scratch-real-bank-kinds
 (implies (assoc-eq bank acl2::*s14-scratch-layout*) (not (member-eq bank '(:rom :tape :kc :vc))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal member-equal (:e car) (:e cdr) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-legal-row-natural
 (implies (s14-scratch-logical-rowp w row) (natp row)) :hints (("Goal" :in-theory (enable s14-scratch-logical-rowp)))))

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

(defun s14-scratch-board-coordinate (prior rx) (s14-scratch-native-counter-values (s14-snapshot-state-env prior 1 rx)))

(defun s14-scratch-board-address-domain (prior rx)
 (let ((env (s14-snapshot-state-env prior 1 rx)))
  (and (svex-env-boolmasks-ok env (s14-scratch-native-types)) (s14-scratch-operating-domain (s14-scratch-native-counter-values env)))))

(defun s14-scratch-board-instruction (prior rx) (nth (nth 0 (s14-scratch-board-coordinate prior rx)) *s14-pc-insns*))

(defun s14-scratch-instruction-address (arg prior rx) (acl2::tp-address arg (s14-scratch-logical-counter-inputs (s14-scratch-board-coordinate prior rx))))

(local (defthmd s14-scratch-prior-bank-is-in-fitted-range
 (iff (member-eq bank (s14-scratch-native-bank-names)) (assoc-eq bank acl2::*s14-scratch-layout*))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-native-bank-names (:e strip-cars) member-equal assoc-equal
             (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-row-wire-list-is-the-signed-address-port
 (equal (s14-scratch-native-port-wires bank wr) (s14-scratch-row-address-names bank wr))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-native-port-wires s14-native-strobe-catalog
     s14-scratch-row-address-names s14-native-scratch-row) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-catalog-bank-is-an-ordinary-operand
 (implies (assoc-eq (car arg) acl2::*s14-scratch-layout*)
     (and (equal (s14-read-bank arg) (car arg)) (equal (car (acl2::tp-address arg local)) (car arg))))
 :hints (("Goal" :use ((:instance s14-scratch-real-bank-kinds (bank (car arg))))
    :in-theory (e/d (s14-read-bank acl2::tp-address) (acl2::tp-indices))))))

(local (defthmd s14-scratch-canonical-key-has-natural-flat-address
 (implies (s14-scratch-address-keyp key)
   (and (natp (s14-flat-address key)) (s14-scratch-logical-rowp (caddr (assoc-eq (car key) acl2::*s14-scratch-layout*)) (s14-flat-address key))
        (equal (s14-scratch-m1-key (car key) (s14-flat-address key)) key)))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-address-keyp s14-scratch-legal-row-natural) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-live-operand-and-destination-are-members
 (implies (and (assoc-eq (car x) acl2::*s14-scratch-layout*)
   (or (equal x (cadr ins)) (member-equal x (cddr ins))))
   (member-equal x (cdr ins)))
 :hints (("Goal" :cases ((consp (cdr ins)))
       :in-theory (e/d (member-equal) (assoc-equal))))))

(defthmd s14-every-ordinary-live-board-operand-has-its-original-m1-key
 (let* ((ins (s14-scratch-board-instruction prior rx)) (key (s14-scratch-instruction-address arg prior rx)))
 (implies (and (s14-scratch-board-address-domain prior rx) (assoc-eq (car arg) acl2::*s14-scratch-layout*)
         (or (equal arg (cadr ins)) (member-equal arg (cddr ins))))
   (s14-scratch-address-keyp key)))
 :hints (("Goal" :use ((:instance s14-scratch-live-operand-and-destination-are-members (x arg) (ins (s14-scratch-board-instruction prior rx)))
     (:instance s14-all-104-legal-instruction-sites-have-canonical-in-bounds-ordinary-scratch-addresses
       (pc (nth 0 (s14-scratch-board-coordinate prior rx))) (i (nth 1 (s14-scratch-board-coordinate prior rx)))
       (j (nth 2 (s14-scratch-board-coordinate prior rx))) (k (nth 3 (s14-scratch-board-coordinate prior rx)))
       (ell (nth 4 (s14-scratch-board-coordinate prior rx))) (pos (nth 5 (s14-scratch-board-coordinate prior rx)))))
 :in-theory (union-theories '(s14-scratch-board-address-domain s14-scratch-board-coordinate s14-scratch-board-instruction
    s14-scratch-instruction-address s14-scratch-logical-counter-inputs s14-scratch-operating-domain)
     (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-the-real-word-memory-port-at-every-original-m1-operand-has-its-m1-address
 (let* ((ins (s14-scratch-board-instruction prior rx)) (key (s14-scratch-instruction-address arg prior rx)) (bank (car arg)))
 (implies (and (s14-scratch-board-address-domain prior rx) (assoc-eq bank acl2::*s14-scratch-layout*) (booleanp wr)
        (if wr (equal arg (cadr ins)) (member-equal arg (cddr ins))))
  (equal (s14-scratch-logical-port-address bank wr prior rx) (s14-flat-address key))))
 :hints (("Goal" :use (s14-every-ordinary-live-board-operand-has-its-original-m1-key
       (:instance s14-scratch-canonical-key-has-natural-flat-address (key (s14-scratch-instruction-address arg prior rx)))
       (:instance s14-all-m1-scratch-read-and-write-offsets-are-sampled-by-the-native-half-clock (rst 1))
       (:instance s14-scratch-catalog-bank-is-an-ordinary-operand (local (s14-scratch-logical-counter-inputs (s14-scratch-board-coordinate prior rx))))
       (:instance s14-scratch-address-in-the-native-word-memory-is-the-observed-physical-address (writep wr) (bank (car arg))))
   :in-theory (union-theories '(s14-scratch-board-address-domain s14-scratch-board-coordinate s14-scratch-board-instruction
       s14-scratch-instruction-address s14-scratch-prior-bank-is-in-fitted-range s14-scratch-row-wire-list-is-the-signed-address-port
       booleanp (:e booleanp)) (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-an-enabled-original-scratch-operand-reaches-the-fitted-fetch-register-with-its-m1-value
 (let* ((ins (s14-scratch-board-instruction prior rx)) (bank (car arg)) (row (assoc-eq bank acl2::*s14-scratch-layout*))
        (key (s14-scratch-instruction-address arg prior rx)) (slot (s14-flat-address key)))
  (implies (and row (bitp rx) (s14-scratch-board-address-domain prior rx) (member-equal arg (cddr ins))
         (equal (s14-scratch-sampled-read-enable bank prior rx) 1) (member-equal slot defined)
         (s14-scratch-defined-words-agree bank prior ram defined rom tape))
   (equal (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx))
          (loghead (cadddr row) (acl2::tp-read key ram rom tape)))))
 :hints (("Goal" :use (s14-every-ordinary-live-board-operand-has-its-original-m1-key
   (:instance s14-the-real-word-memory-port-at-every-original-m1-operand-has-its-m1-address (wr nil))
   (:instance s14-scratch-canonical-key-has-natural-flat-address (key (s14-scratch-instruction-address arg prior rx)))
   (:instance s14-scratch-catalog-bank-is-an-ordinary-operand (local (s14-scratch-logical-counter-inputs (s14-scratch-board-coordinate prior rx))))
   (:instance s14-scratch-defined-words-agree-necc (bank (car arg)) (physical prior) (probe (s14-flat-address (s14-scratch-instruction-address arg prior rx))))
   (:instance s14-every-fitted-scratch-registered-word-captures-the-addressed-prior-word-or-frames (bank (car arg)))
   (:instance s14-scratch-read-logical-pre-base (bank (car arg)) (w (caddr (assoc-eq (car arg) acl2::*s14-scratch-layout*)))))
    :in-theory (union-theories '(s14-scratch-m1-bits s14-scratch-fetched-word s14-scratch-stored-row
     s14-scratch-instruction-address (:e booleanp) (:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-scratch-original-args-provide-m1-value
 (implies (and (member-equal arg operands) (consp arg))
  (member-equal (list (acl2::tp-address arg local) (acl2::tp-read (acl2::tp-address arg local) ram rom tape))
               (acl2::tp-args operands local ram rom tape)))
 :hints (("Goal" :induct (len operands) :in-theory (e/d (acl2::tp-args member-equal) (acl2::tp-address acl2::tp-read))))))

(local (defthmd s14-scratch-typed-reference-is-a-cons
 (implies (assoc-eq (car arg) acl2::*s14-scratch-layout*) (consp arg))
 :hints (("Goal" :cases ((consp arg)) :in-theory (e/d () (assoc-equal))))))

(defthmd s14-every-defined-ordinary-native-fetch-is-the-width-encoding-of-its-original-tp-args-entry
 (let* ((ins (s14-scratch-board-instruction prior rx)) (bank (car arg)) (row (assoc-eq bank acl2::*s14-scratch-layout*))
        (local (s14-scratch-logical-counter-inputs (s14-scratch-board-coordinate prior rx)))
        (key (acl2::tp-address arg local)) (value (acl2::tp-read key ram rom tape)))
  (implies (and row (bitp rx) (s14-scratch-board-address-domain prior rx) (member-equal arg (cddr ins))
         (equal (s14-scratch-sampled-read-enable bank prior rx) 1) (member-equal (s14-flat-address key) defined)
         (s14-scratch-defined-words-agree bank prior ram defined rom tape))
   (and (member-equal (list key value) (acl2::tp-args (cddr ins) local ram rom tape))
        (equal (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx)) (loghead (cadddr row) value)))))
 :hints (("Goal" :use (s14-scratch-typed-reference-is-a-cons s14-an-enabled-original-scratch-operand-reaches-the-fitted-fetch-register-with-its-m1-value
    (:instance s14-scratch-original-args-provide-m1-value (operands (cddr (s14-scratch-board-instruction prior rx)))
           (local (s14-scratch-logical-counter-inputs (s14-scratch-board-coordinate prior rx)))))
   :cases ((consp arg))
  :in-theory (union-theories '(s14-scratch-instruction-address (:e assoc-equal) (:e car)) (theory 'minimal-theory))
  :do-not-induct t)))
