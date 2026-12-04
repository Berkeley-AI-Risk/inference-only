; Track initialized logical rows across the original TP-ENGINE and the
; complete fitted board. Cold RAM is unrestricted. A row becomes valid only
; after the matched physical M1 store. A later read uses the original TP-READ.
(in-package "SV")

(include-book "native-scratch-word-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "addresses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s14-scratch-two-index-bankp (bank) (if (member-eq bank '(:score :prob)) t nil))

(defun s14-scratch-m1-key (bank row)
 (if (s14-scratch-two-index-bankp bank) (list bank (logtail 7 row) (loghead 7 row)) (list bank row)))

(defun s14-scratch-address-keyp (key)
 (let* ((bank (car key)) (r (assoc-eq bank acl2::*s14-scratch-layout*)) (row (s14-flat-address key)))
  (and r (s14-scratch-logical-rowp (caddr r) row) (equal (s14-scratch-m1-key bank row) key))))

(defun s14-scratch-m1-bits (bank row ram rom tape)
 (loghead (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)) (acl2::tp-read (s14-scratch-m1-key bank row) ram rom tape)))

(local (defthmd s14-scratch-split-then-merge-row
 (implies (natp row) (equal (+ (* 128 (logtail 7 row)) (loghead 7 row)) row))
 :hints (("Goal" :use ((:instance bitops::logapp-of-logtail (bitops::x row) (bitops::n 7)))
    :in-theory (e/d (logapp ash) (bitops::logapp-of-logtail))))))

(local (defthmd s14-scratch-real-bank-kinds
 (implies (assoc-eq bank acl2::*s14-scratch-layout*) (not (member-eq bank '(:rom :tape :kc :vc))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal member-equal (:e car) (:e cdr) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-ordinary-flat-inverts-its-key
 (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp row))
   (equal (s14-flat-address (s14-scratch-m1-key bank row)) row))
 :hints (("Goal" :use (s14-scratch-real-bank-kinds)
  :in-theory (e/d (s14-flat-address s14-scratch-m1-key s14-scratch-two-index-bankp s14-scratch-split-then-merge-row member-equal nth)
  (loghead logtail s14-rom-offset acl2::tp-product)) :do-not-induct t))))

(local (defthmd s14-scratch-get-after-put-of-key
 (equal (acl2::tp-get key (put-assoc-equal idx v ram)) (if (equal key idx) v (acl2::tp-get key ram)))
 :hints (("Goal" :induct (put-assoc-equal idx v ram) :in-theory (enable acl2::tp-get)))))

(local (defthmd s14-scratch-key-banks-and-index-determine-owner
 (let ((key (s14-scratch-m1-key bank probe)))
  (implies (and (natp probe) (s14-scratch-address-keyp dst))
   (equal (and (equal (butlast key 1) (butlast dst 1)) (equal (car (last key)) (car (last dst))))
          (and (equal (car dst) bank) (equal (s14-flat-address dst) probe)))))
 :hints (("Goal" :use ((:instance s14-scratch-split-then-merge-row (row (s14-flat-address dst)))
                       (:instance s14-scratch-split-then-merge-row (row probe)))
 :in-theory (e/d (s14-scratch-address-keyp s14-scratch-m1-key s14-scratch-two-index-bankp s14-scratch-logical-rowp)
   (s14-flat-address loghead logtail)) :do-not-induct t))))

(defthmd s14-m1-ordinary-scratch-read-after-an-addressed-store
 (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe) (s14-scratch-address-keyp dst))
  (equal (s14-scratch-m1-bits bank probe (acl2::tp-write dst value ram) rom tape)
   (if (and (equal (car dst) bank) (equal (s14-flat-address dst) probe))
     (loghead (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)) (ifix value))
     (s14-scratch-m1-bits bank probe ram rom tape))))
 :hints (("Goal" :use (s14-scratch-real-bank-kinds s14-scratch-key-banks-and-index-determine-owner)
 :in-theory (e/d (s14-scratch-m1-bits acl2::tp-read acl2::tp-write s14-scratch-get-after-put-of-key)
   (acl2::tp-get s14-scratch-m1-key s14-flat-address s14-scratch-address-keyp loghead))
 :do-not-induct t)))

(local (defthmd s14-scratch-parent-first-of-proper-destination
 (implies (and (true-listp x) (consp (butlast x 1)))
     (equal (car (butlast x 1)) (car x)))
 :hints (("Goal" :in-theory (enable butlast take)))))

(local (defthmd s14-scratch-other-object-changes-no-visible-word
 (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (true-listp dst) (not (equal (car dst) bank)))
  (equal (s14-scratch-m1-bits bank probe (acl2::tp-write dst value ram) rom tape)
         (s14-scratch-m1-bits bank probe ram rom tape)))
 :hints (("Goal" :use (s14-scratch-real-bank-kinds (:instance s14-scratch-parent-first-of-proper-destination (x dst)))
 :in-theory (e/d (s14-scratch-m1-bits s14-scratch-m1-key s14-scratch-two-index-bankp acl2::tp-read acl2::tp-write
                  s14-scratch-get-after-put-of-key)
    (acl2::tp-get butlast s14-flat-address loghead logtail)) :do-not-induct t))))

(acl2::defun-sk s14-scratch-defined-words-agree (bank physical ram defined rom tape)
 (forall probe (implies (and (s14-scratch-logical-rowp (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) probe)
                              (member-equal probe defined))
  (equal (s14-scratch-stored-row bank probe physical) (s14-scratch-m1-bits bank probe ram rom tape)))))

(in-theory (disable s14-scratch-defined-words-agree s14-scratch-defined-words-agree-necc))

(defthmd s14-native-cold-scratch-needs-no-physical-initialization
 (s14-scratch-defined-words-agree bank physical ram nil rom tape)
 :hints (("Goal" :in-theory (e/d (s14-scratch-defined-words-agree member-equal)
   (s14-scratch-stored-row s14-scratch-m1-bits s14-scratch-logical-rowp)))))

(defun s14-scratch-active-destination (bank writing dst) (and writing (equal (car dst) bank)))

(defun s14-scratch-approved-write (bank writing dst value port)
 (let* ((live (s14-scratch-active-destination bank writing dst)) (w (cadddr (assoc-eq bank acl2::*s14-scratch-layout*))))
  (and (or (not writing) (true-listp dst))
       (equal (car port) (if live 1 0))
       (or (not live) (and (s14-scratch-address-keyp dst) (equal (caddr port) (s14-flat-address dst))
                        (equal (nth 4 port) (loghead w (ifix value))))))))

(defun s14-scratch-defined-after (bank writing dst defined)
 (if (s14-scratch-active-destination bank writing dst) (cons (s14-flat-address dst) defined) defined))

(defun s14-scratch-m1-updated-ram (writing dst value ram) (if writing (acl2::tp-write dst value ram) ram))

(local (defthmd s14-scratch-legal-row-natural
 (implies (s14-scratch-logical-rowp w row) (natp row)) :hints (("Goal" :in-theory (enable s14-scratch-logical-rowp)))))

(local (defthmd s14-scratch-preserves-the-value-at-every-defined-m1-address
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)) (port (s14-scratch-word-port bank prior rx)))
 (implies (and row (bitp rx) (s14-scratch-port-typedp w port) (s14-scratch-approved-write bank writing dst value port)
        (s14-scratch-defined-words-agree bank prior ram defined rom tape) (s14-scratch-logical-rowp w probe)
        (member-equal probe (s14-scratch-defined-after bank writing dst defined)))
  (equal (s14-scratch-stored-row bank probe (s14-public-native-high prior 1 rx))
       (s14-scratch-m1-bits bank probe (s14-scratch-m1-updated-ram writing dst value ram) rom tape))))
 :hints (("Goal" :use (s14-native-ordinary-scratch-ports-execute-one-synchronous-word-memory-clock
     s14-m1-ordinary-scratch-read-after-an-addressed-store s14-scratch-other-object-changes-no-visible-word
    (:instance s14-scratch-defined-words-agree-necc (physical prior)))
 :in-theory (union-theories '(s14-scratch-approved-write s14-scratch-defined-after s14-scratch-active-destination
   s14-scratch-m1-updated-ram s14-scratch-logical-store s14-scratch-legal-row-natural member-equal car-cons cdr-cons (:e equal))
      (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-every-matched-m1-store-preserves-all-defined-ordinary-scratch-words
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)) (port (s14-scratch-word-port bank prior rx)))
 (implies (and row (bitp rx) (s14-scratch-port-typedp w port) (s14-scratch-approved-write bank writing dst value port)
        (s14-scratch-defined-words-agree bank prior ram defined rom tape))
  (s14-scratch-defined-words-agree bank (s14-public-native-high prior 1 rx)
    (s14-scratch-m1-updated-ram writing dst value ram) (s14-scratch-defined-after bank writing dst defined) rom tape)))
 :hints (("Goal" :expand ((s14-scratch-defined-words-agree bank (s14-public-native-high prior 1 rx)
    (s14-scratch-m1-updated-ram writing dst value ram) (s14-scratch-defined-after bank writing dst defined) rom tape))
  :use ((:instance s14-scratch-preserves-the-value-at-every-defined-m1-address
    (probe (s14-scratch-defined-words-agree-witness bank (s14-public-native-high prior 1 rx)
      (s14-scratch-m1-updated-ram writing dst value ram) (s14-scratch-defined-after bank writing dst defined) rom tape))))
  :in-theory (theory 'minimal-theory) :do-not-induct t)))

(defthmd s14-fetched-native-scratch-word-is-the-m1-value-at-its-initialized-address
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)) (port (s14-scratch-word-port bank prior rx))
        (slot (cadddr port)))
 (implies (and row (bitp rx) (s14-scratch-port-typedp w port) (equal (cadr port) 1)
       (member-equal slot defined) (s14-scratch-defined-words-agree bank prior ram defined rom tape))
  (equal (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx)) (s14-scratch-m1-bits bank slot ram rom tape))))
 :hints (("Goal" :use ((:instance s14-native-ordinary-scratch-ports-execute-one-synchronous-word-memory-clock
    (probe (cadddr (s14-scratch-word-port bank prior rx))))
   (:instance s14-scratch-defined-words-agree-necc (physical prior) (probe (cadddr (s14-scratch-word-port bank prior rx)))))
 :in-theory (union-theories '(s14-scratch-port-typedp (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-original-txn (rom s)
 (if (zp (nfix (acl2::tp-get :age s)))
   (acl2::tp-transaction (acl2::tp-decode (car (acl2::tp-get :plan s)) (nfix (acl2::tp-get :index s)))
                         (acl2::tp-get :ram s) rom (acl2::tp-get :tape s))
   (acl2::tp-get :txn s)))

(defun s14-scratch-original-write-clock (rom s)
 (equal (nfix (acl2::tp-get :age s)) (1- (acl2::tp-slot (car (s14-scratch-original-txn rom s))))))

(local (defthmd s14-scratch-get-after-engine-set
 (equal (acl2::tp-get key (acl2::tp-set idx val s)) (if (equal key idx) val (acl2::tp-get key s)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-set s14-scratch-get-after-put-of-key) (theory 'minimal-theory))))))

(defthmd s14-genuine-m1-engine-ram-advances-exactly-at-its-actual-instruction-store
 (let* ((tx (s14-scratch-original-txn rom s)) (writing (s14-scratch-original-write-clock rom s))
        (next (mv-nth 0 (acl2::tp-engine rom s))))
  (equal (acl2::tp-get :ram next) (s14-scratch-m1-updated-ram writing (nth 2 tx) (nth 3 tx) (acl2::tp-get :ram s))))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-original-txn s14-scratch-original-write-clock s14-scratch-m1-updated-ram
   acl2::tp-engine acl2::tp-reply s14-scratch-get-after-engine-set mv-nth (:e mv-nth) (:e equal) (:e zp) (:e nth) car-cons cdr-cons)
     (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-qualified-engine-clock (bank prior rx rom s)
 (let* ((tx (s14-scratch-original-txn rom s)) (port (s14-scratch-word-port bank prior rx))
       (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
  (and (s14-scratch-port-typedp w port)
       (s14-scratch-approved-write bank (s14-scratch-original-write-clock rom s) (nth 2 tx) (nth 3 tx) port))))

(defun s14-scratch-defined-by-engine-clock (bank defined rom s)
 (s14-scratch-defined-after bank (s14-scratch-original-write-clock rom s) (nth 2 (s14-scratch-original-txn rom s)) defined))

(defthmd s14-one-qualified-genuine-m1-instruction-clock-preserves-native-initialized-scratch
 (let ((next (mv-nth 0 (acl2::tp-engine rom s))))
 (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (bitp rx) (s14-scratch-qualified-engine-clock bank prior rx rom s)
    (s14-scratch-defined-words-agree bank prior (acl2::tp-get :ram s) defined rom tape))
  (s14-scratch-defined-words-agree bank (s14-public-native-high prior 1 rx) (acl2::tp-get :ram next)
                      (s14-scratch-defined-by-engine-clock bank defined rom s) rom tape)))
 :hints (("Goal" :use ((:instance s14-every-matched-m1-store-preserves-all-defined-ordinary-scratch-words
      (writing (s14-scratch-original-write-clock rom s)) (dst (nth 2 (s14-scratch-original-txn rom s)))
      (value (nth 3 (s14-scratch-original-txn rom s))) (ram (acl2::tp-get :ram s))))
   :in-theory (union-theories '(s14-genuine-m1-engine-ram-advances-exactly-at-its-actual-instruction-store
             s14-scratch-qualified-engine-clock s14-scratch-defined-by-engine-clock)
         (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-run-genuine-engine (bank physical rom s defined pins)
 (if (endp pins) (list physical s defined)
   (b* (((mv next & &) (acl2::tp-engine rom s))
        (newdefs (s14-scratch-defined-by-engine-clock bank defined rom s)))
   (s14-scratch-run-genuine-engine bank (s14-public-native-high physical 1 (car pins)) rom next newdefs (cdr pins)))))

(defun s14-scratch-qualified-engine-run (bank physical rom s pins)
 (declare (xargs :measure (len pins) :hints (("Goal" :in-theory (e/d (len) (s14-scratch-qualified-engine-clock s14-public-native-high acl2::tp-engine)) :do-not '(preprocess)))))
 (if (endp pins) t
  (b* ((rx (car pins)) ((mv next & &) (acl2::tp-engine rom s)))
   (and (bitp rx) (s14-scratch-qualified-engine-clock bank physical rx rom s)
        (s14-scratch-qualified-engine-run bank (s14-public-native-high physical 1 rx) rom next (cdr pins))))))

(local (defthmd s14-scratch-engine-run-preserves-previously-defined-words
 (let ((run (s14-scratch-run-genuine-engine bank physical rom s defined pins)))
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (s14-scratch-qualified-engine-run bank physical rom s pins)
       (s14-scratch-defined-words-agree bank physical (acl2::tp-get :ram s) defined rom tape))
     (s14-scratch-defined-words-agree bank (car run) (acl2::tp-get :ram (cadr run)) (caddr run) rom tape)))
 :hints (("Goal" :induct (s14-scratch-run-genuine-engine bank physical rom s defined pins)
 :in-theory (union-theories '(s14-scratch-run-genuine-engine s14-scratch-qualified-engine-run
    s14-one-qualified-genuine-m1-instruction-clock-preserves-native-initialized-scratch car-cons cdr-cons endp) (theory 'minimal-theory))))))

(defthmd s14-all-native-scratch-words-written-during-any-qualified-original-m1-engine-run-have-their-m1-values
 (let* ((run (s14-scratch-run-genuine-engine bank physical rom s nil pins)) (row (assoc-eq bank acl2::*s14-scratch-layout*)))
  (implies (and row (s14-scratch-qualified-engine-run bank physical rom s pins)
     (s14-scratch-logical-rowp (caddr row) probe) (member-equal probe (caddr run)))
   (equal (s14-scratch-stored-row bank probe (car run)) (s14-scratch-m1-bits bank probe (acl2::tp-get :ram (cadr run)) rom tape))))
 :hints (("Goal" :use ((:instance s14-scratch-engine-run-preserves-previously-defined-words (defined nil))
    (:instance s14-scratch-defined-words-agree-necc (physical (car (s14-scratch-run-genuine-engine bank physical rom s nil pins)))
        (ram (acl2::tp-get :ram (cadr (s14-scratch-run-genuine-engine bank physical rom s nil pins))))
        (defined (caddr (s14-scratch-run-genuine-engine bank physical rom s nil pins)))))
  :in-theory (union-theories '(s14-native-cold-scratch-needs-no-physical-initialization) (theory 'minimal-theory)) :do-not-induct t)))
