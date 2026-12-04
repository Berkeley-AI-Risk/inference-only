; A reached operand on the original active TP-ENGINE run is already defined.
; Match the five fitted prior counter values and opcode, propagate each earlier
; local store, and bind the captured next native registered word to TP-ARGS.
(in-package "SV")

(include-book "native-scratch-cold-word-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "native-scratch-m1-operand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s14-scratch-real-bank-kinds
 (implies (assoc-eq bank acl2::*s14-scratch-layout*) (not (member-eq bank '(:rom :tape :kc :vc))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal member-equal (:e car) (:e cdr) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-legal-row-natural
 (implies (s14-scratch-logical-rowp w row) (natp row)) :hints (("Goal" :in-theory (enable s14-scratch-logical-rowp)))))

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

(local (defthmd s14-scratch-original-args-provide-m1-value
 (implies (and (member-equal arg operands) (consp arg))
  (member-equal (list (acl2::tp-address arg local) (acl2::tp-read (acl2::tp-address arg local) ram rom tape))
               (acl2::tp-args operands local ram rom tape)))
 :hints (("Goal" :induct (len operands) :in-theory (e/d (acl2::tp-args member-equal) (acl2::tp-address acl2::tp-read))))))

(local (defthmd s14-scratch-typed-reference-is-a-cons
 (implies (assoc-eq (car arg) acl2::*s14-scratch-layout*) (consp arg))
 :hints (("Goal" :cases ((consp arg)) :in-theory (e/d () (assoc-equal))))))

(local (defthmd s14-scratch-engine-run-preserves-previously-defined-words
 (let ((run (s14-scratch-run-genuine-engine bank physical rom s defined pins)))
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (s14-scratch-qualified-engine-run bank physical rom s pins)
       (s14-scratch-defined-words-agree bank physical (acl2::tp-get :ram s) defined rom tape))
     (s14-scratch-defined-words-agree bank (car run) (acl2::tp-get :ram (cadr run)) (caddr run) rom tape)))
 :hints (("Goal" :induct (s14-scratch-run-genuine-engine bank physical rom s defined pins)
 :in-theory (union-theories '(s14-scratch-run-genuine-engine s14-scratch-qualified-engine-run
    s14-one-qualified-genuine-m1-instruction-clock-preserves-native-initialized-scratch car-cons cdr-cons endp) (theory 'minimal-theory))))))

(defun s14-scratch-two-counter-envs-match (a b)
 (and (equal (nfix (acl2::tp-get 'acl2::i a)) (nfix (acl2::tp-get 'acl2::i b)))
      (equal (nfix (acl2::tp-get 'acl2::j a)) (nfix (acl2::tp-get 'acl2::j b)))
      (equal (nfix (acl2::tp-get 'acl2::k a)) (nfix (acl2::tp-get 'acl2::k b)))
      (equal (nfix (acl2::tp-get 'acl2::ell a)) (nfix (acl2::tp-get 'acl2::ell b)))
      (equal (nfix (acl2::tp-get 'acl2::pos a)) (nfix (acl2::tp-get 'acl2::pos b)))))

(defun s14-scratch-legal-counter (x) (member-eq x '(acl2::i acl2::j acl2::k acl2::ell acl2::pos)))

(defun s14-scratch-index-uses-real-counters (x)
 (if (atom x) (or (integerp x) (s14-scratch-legal-counter x))
    (and (s14-scratch-legal-counter (cadr x))
         (or (not (member-eq (car x) '(acl2::qcoord acl2::kvcoord))) (s14-scratch-legal-counter (caddr x))))))

(defun s14-scratch-indices-use-real-counters (xs)
 (if (atom xs) t (and (s14-scratch-index-uses-real-counters (car xs)) (s14-scratch-indices-use-real-counters (cdr xs)))))

(defun s14-scratch-address-uses-real-counters (arg)
 (s14-scratch-indices-use-real-counters (if (eq (car arg) :rom) (cddr arg) (cdr arg))))

(defun s14-scratch-operands-use-real-counters (args)
 (if (atom args) t (and (s14-scratch-address-uses-real-counters (car args)) (s14-scratch-operands-use-real-counters (cdr args)))))

(defun s14-scratch-code-uses-real-counters (code)
 (if (atom code) t (and (s14-scratch-operands-use-real-counters (cdar code)) (s14-scratch-code-uses-real-counters (cdr code)))))

(local (defthmd s14-scratch-index-count-agrees
 (implies (and (s14-scratch-legal-counter x) (s14-scratch-two-counter-envs-match a b))
  (equal (nfix (acl2::tp-get x a)) (nfix (acl2::tp-get x b))))
 :hints (("Goal" :in-theory (e/d (s14-scratch-legal-counter s14-scratch-two-counter-envs-match) (acl2::tp-get nfix))))))

(local (defthmd s14-scratch-index-value-agrees
 (implies (and (s14-scratch-index-uses-real-counters x) (s14-scratch-two-counter-envs-match a b))
  (equal (acl2::tp-index x a) (acl2::tp-index x b)))
 :hints (("Goal" :use (s14-scratch-index-count-agrees
        (:instance s14-scratch-index-count-agrees (x (cadr x)))
        (:instance s14-scratch-index-count-agrees (x (caddr x))))
 :in-theory (e/d (s14-scratch-index-uses-real-counters acl2::tp-index)
     (s14-scratch-two-counter-envs-match s14-scratch-legal-counter acl2::tp-get nfix)) :do-not-induct t))))

(local (defthmd s14-scratch-index-list-agrees
 (implies (and (s14-scratch-indices-use-real-counters xs) (s14-scratch-two-counter-envs-match a b))
  (equal (acl2::tp-indices xs a) (acl2::tp-indices xs b)))
 :hints (("Goal" :induct (len xs) :in-theory (union-theories '(acl2::tp-indices s14-scratch-indices-use-real-counters
   s14-scratch-index-value-agrees (:induction len) atom car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-instruction-at-legal-site-uses-real-counters
 (implies (and (s14-scratch-code-uses-real-counters code) (natp index) (< index (len code)))
   (s14-scratch-operands-use-real-counters (cdr (nth index code))))
 :hints (("Goal" :induct (nth index code) :in-theory (e/d (s14-scratch-code-uses-real-counters nth)
       (s14-scratch-operands-use-real-counters))))))

(local (defthmd s14-scratch-real-counters-for-each-operand
 (implies (and (s14-scratch-operands-use-real-counters args) (member-equal arg args))
  (s14-scratch-address-uses-real-counters arg))
 :hints (("Goal" :induct (len args) :in-theory (e/d (s14-scratch-operands-use-real-counters member-equal)
   (s14-scratch-address-uses-real-counters))))))

(local (defthmd s14-scratch-cursor-address-language-of-every-fitted-site
 (let ((ins (s14-scratch-board-instruction prior rx)))
   (implies (and (s14-scratch-board-address-domain prior rx)
      (or (equal arg (cadr ins)) (member-equal arg (cddr ins)))) (s14-scratch-address-uses-real-counters arg)))
 :hints (("Goal" :use ((:instance s14-scratch-instruction-at-legal-site-uses-real-counters
    (code *s14-pc-insns*) (index (nth 0 (s14-scratch-board-coordinate prior rx))))
    (:instance s14-scratch-real-counters-for-each-operand (args (cdr (s14-scratch-board-instruction prior rx)))))
   :in-theory (union-theories '(s14-scratch-board-instruction s14-scratch-board-address-domain
    s14-scratch-board-coordinate s14-scratch-operating-domain (:e len) (:e s14-scratch-address-uses-real-counters) (:e s14-scratch-code-uses-real-counters)
    member-equal (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-every-fitted-operand-and-destination-address-agrees-at-the-matching-original-cursor
 (let ((ins (s14-scratch-board-instruction prior rx)) (local (s14-scratch-logical-counter-inputs (s14-scratch-board-coordinate prior rx))))
  (implies (and (s14-scratch-board-address-domain prior rx)
     (s14-scratch-two-counter-envs-match local env)
     (or (equal arg (cadr ins)) (member-equal arg (cddr ins))))
    (equal (acl2::tp-address arg local) (acl2::tp-address arg env))))
 :hints (("Goal" :use (s14-scratch-cursor-address-language-of-every-fitted-site)
 :in-theory (union-theories '(s14-scratch-address-uses-real-counters acl2::tp-address s14-scratch-index-list-agrees)
  (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-reached-cursor-agrees (prior rx now)
 (let* ((dec (acl2::s14-cold-current-decode now))
        (local (s14-scratch-logical-counter-inputs (s14-scratch-board-coordinate prior rx))))
  (and (equal (s14-scratch-board-instruction prior rx) (car dec))
       (s14-scratch-two-counter-envs-match local (cadr dec)))))

(local (defthmd s14-scratch-reached-geometry
 (let* ((dec (acl2::s14-cold-current-decode now)) (key (acl2::tp-address arg (cadr dec))) (bank (car arg)))
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (s14-scratch-board-address-domain prior rx)
     (s14-scratch-reached-cursor-agrees prior rx now) (member-equal arg (cddar dec)))
   (and (consp arg) (not (acl2::s14-outside-scratch bank)) (natp (s14-flat-address key))
        (equal (s14-scratch-m1-key bank (s14-flat-address key)) key)
        (equal (s14-scratch-instruction-address arg prior rx) key))))
 :hints (("Goal" :use ((:instance s14-every-fitted-operand-and-destination-address-agrees-at-the-matching-original-cursor
        (env (cadr (acl2::s14-cold-current-decode now))))
    s14-every-ordinary-live-board-operand-has-its-original-m1-key
    (:instance s14-scratch-canonical-key-has-natural-flat-address (key (s14-scratch-instruction-address arg prior rx)))
    (:instance s14-scratch-catalog-bank-is-an-ordinary-operand (local (s14-scratch-logical-counter-inputs (s14-scratch-board-coordinate prior rx))))
    (:instance s14-scratch-real-bank-kinds (bank (car arg))) s14-scratch-typed-reference-is-a-cons)
 :in-theory (union-theories '(s14-scratch-instruction-address s14-scratch-reached-cursor-agrees acl2::s14-outside-scratch)
 (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-members-from-every-original-plan
 (let* ((mrun (acl2::s14-cold-original-prefix (len pins) rom s nil)) (now (car mrun)) (dec (acl2::s14-cold-current-decode now))
        (key (acl2::tp-address arg (cadr dec))) (bank (car arg)) (nrun (s14-scratch-run-genuine-engine bank physical rom s nil pins)))
 (implies (and (natp start) (posp count) (<= (+ start count) 128) (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
      (equal (nfix (acl2::tp-get :index s)) 0) (zp (nfix (acl2::tp-get :age s))) (s14-scratch-live-pin-prefixp rom s pins)
      (consp (acl2::tp-get :plan now)) (assoc-eq bank acl2::*s14-scratch-layout*) (s14-scratch-board-address-domain prior rx)
      (s14-scratch-reached-cursor-agrees prior rx now) (member-equal arg (cddar dec)))
   (and (equal (cadr nrun) now) (member-equal (s14-flat-address key) (caddr nrun)))))
 :hints (("Goal" :use ((:instance s14-scratch-reached-geometry (now (car (acl2::s14-cold-original-prefix (len pins) rom s nil))))
  (:instance acl2::s14-every-actual-ordinary-original-m1-fetch-is-defined-before-it-reads
     (acl2::edges (len pins)) (acl2::start start) (acl2::count count) (acl2::rom rom) (acl2::s s) (acl2::arg arg))
  (:instance s14-every-ordinary-m1-mark-from-a-genuine-engine-prefix-is-a-defined-native-word (bank (car arg))
    (probe (s14-flat-address (acl2::tp-address arg (cadr (acl2::s14-cold-current-decode (car (acl2::s14-cold-original-prefix (len pins) rom s nil)))))))))
 :in-theory (theory 'minimal-theory) :do-not-induct t))))

(local (defthmd s14-scratch-value-of-reached-operand
 (let* ((dec (acl2::s14-cold-current-decode now)) (argkey (acl2::tp-address arg (cadr dec))) (bank (car arg))
        (row (assoc-eq bank acl2::*s14-scratch-layout*)) (ram (acl2::tp-get :ram now)) (tape (acl2::tp-get :tape now))
        (value (acl2::tp-read argkey ram rom tape)))
 (implies (and row (bitp rx) (s14-scratch-board-address-domain prior rx) (s14-scratch-reached-cursor-agrees prior rx now)
     (member-equal arg (cddar dec)) (equal (s14-scratch-sampled-read-enable bank prior rx) 1)
     (member-equal (s14-flat-address argkey) defined) (s14-scratch-defined-words-agree bank prior ram defined rom tape))
   (and (member-equal (list argkey value) (acl2::tp-args (cddar dec) (cadr dec) ram rom tape))
        (equal (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx)) (loghead (cadddr row) value)))))
 :hints (("Goal" :use (s14-scratch-reached-geometry
   (:instance s14-an-enabled-original-scratch-operand-reaches-the-fitted-fetch-register-with-its-m1-value
    (ram (acl2::tp-get :ram now)) (tape (acl2::tp-get :tape now)))
   (:instance s14-scratch-original-args-provide-m1-value (operands (cddar (acl2::s14-cold-current-decode now)))
      (local (cadr (acl2::s14-cold-current-decode now))) (ram (acl2::tp-get :ram now)) (tape (acl2::tp-get :tape now))))
 :in-theory (union-theories '(s14-scratch-reached-cursor-agrees) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-every-reached-ordinary-scratch-fetch-from-cold-captures-the-original-tp-args-value
 (let* ((now (car (acl2::s14-cold-original-prefix (len pins) rom s nil))) (dec (acl2::s14-cold-current-decode now))
        (argkey (acl2::tp-address arg (cadr dec))) (bank (car arg)) (row (assoc-eq bank acl2::*s14-scratch-layout*))
        (run (s14-scratch-run-genuine-engine bank physical rom s nil pins)) (prior (car run))
        (ram (acl2::tp-get :ram now)) (tape (acl2::tp-get :tape now)) (value (acl2::tp-read argkey ram rom tape)))
  (implies (and (natp start) (posp count) (<= (+ start count) 128) (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
      (equal (nfix (acl2::tp-get :index s)) 0) (zp (nfix (acl2::tp-get :age s))) (s14-scratch-live-pin-prefixp rom s pins)
      (s14-scratch-qualified-engine-run bank physical rom s pins) (consp (acl2::tp-get :plan now))
      row (bitp rx) (s14-scratch-board-address-domain prior rx) (s14-scratch-reached-cursor-agrees prior rx now)
      (member-equal arg (cddar dec)) (equal (s14-scratch-sampled-read-enable bank prior rx) 1))
   (and (member-equal (list argkey value) (acl2::tp-args (cddar dec) (cadr dec) ram rom tape))
        (equal (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx)) (loghead (cadddr row) value)))))
 :hints (("Goal" :use ((:instance s14-scratch-members-from-every-original-plan
                  (prior (car (s14-scratch-run-genuine-engine (car arg) physical rom s nil pins))))
      (:instance s14-scratch-engine-run-preserves-previously-defined-words (defined nil) (bank (car arg))
         (tape (acl2::tp-get :tape (car (acl2::s14-cold-original-prefix (len pins) rom s nil)))))
      (:instance s14-scratch-value-of-reached-operand (now (car (acl2::s14-cold-original-prefix (len pins) rom s nil)))
           (prior (car (s14-scratch-run-genuine-engine (car arg) physical rom s nil pins)))
           (defined (caddr (s14-scratch-run-genuine-engine (car arg) physical rom s nil pins)))))
  :in-theory (union-theories '(s14-native-cold-scratch-needs-no-physical-initialization) (theory 'minimal-theory)) :do-not-induct t)))
