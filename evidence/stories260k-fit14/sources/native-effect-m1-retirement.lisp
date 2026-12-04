(in-package "SV")
(include-book "native-effect-m1-commands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil)
; PC103 is the second instruction in the final two-op head block.
; At the last count it stores :best. The distinct :winner has already
; been updated by PC102. The original machine then commits its token.
(defund s14-m1-terminal-max-entry (s)
 (let ((plan (acl2::tp-get :plan s)) (txn (acl2::tp-get :txn s)))
   (and (consp plan) (endp (cdr plan))
        (equal (nfix (acl2::tp-get :age s)) 7)
        (equal (+ 1 (nfix (acl2::tp-get :index s))) (acl2::tp-count (car plan)))
        (equal (car txn) :max) (equal (nth 2 txn) '(:best)))))
(defund s14-m1-final-best (s) (nth 3 (acl2::tp-get :txn s)))
(defund s14-m1-retained-winner (s rom)
 (acl2::tp-read '(:winner) (acl2::tp-get :ram s) rom (acl2::tp-get :tape s)))
(defund s14-m1-finish-effects (s rom)
 (let ((owner (acl2::tp-get :owner s)) (tape (acl2::tp-get :tape s)) (ans (s14-m1-retained-winner s rom)))
  (list (list :write owner '(:best) (s14-m1-final-best s))
        (list :read owner '(:winner) ans) (list :write owner (list :tape (len tape)) ans))))
(local (defthmd s14-m1-read-after-actor-write
 (equal (acl2::tp-get a (put-assoc-equal b v s)) (if (equal a b) v (acl2::tp-get a s)))
 :hints (("Goal" :use (s14-m1-state-field-of-update) :in-theory (union-theories '(acl2::tp-set) (theory 'minimal-theory))))))
(local (defthmd s14-m1-final-best-does-not-clobber-the-distinct-winning-token
 (equal (acl2::tp-read '(:winner) (acl2::tp-write '(:best) val ram) rom tape)
        (acl2::tp-read '(:winner) ram rom tape))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-read acl2::tp-write s14-m1-read-after-actor-write (:e butlast) (:e last) (:e car) (:e cdr)) (theory 'minimal-theory))))))
(defthmd s14-original-last-maximum-store-reads-the-retained-winner-and-commits-its-tape
 (implies (s14-m1-terminal-max-entry s)
   (mv-let (after effects commit) (acl2::tp-engine rom s) (declare (ignore after))
      (and (equal effects (s14-m1-finish-effects s rom))
           (equal commit (list (acl2::tp-get :tape s) (s14-m1-retained-winner s rom))))))
 :hints (("Goal" :in-theory (union-theories '(s14-m1-terminal-max-entry s14-m1-finish-effects s14-m1-final-best
       s14-m1-retained-winner s14-m1-final-best-does-not-clobber-the-distinct-winning-token acl2::tp-engine
       (:e acl2::tp-slot) (:e member-equal) s14-m1-state-field-of-update binary-append endp
       mv-nth (:e mv-nth) (:e zp) (:e binary-+) endp (:e binary-append) car-cons cdr-cons) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-original-terminal-max-fields-after-parser-update
 (implies (or (eq key :partial) (eq key :rx))
  (and (equal (s14-m1-terminal-max-entry (acl2::tp-set key v s)) (s14-m1-terminal-max-entry s))
       (equal (s14-m1-finish-effects (acl2::tp-set key v s) rom) (s14-m1-finish-effects s rom))
       (equal (s14-m1-retained-winner (acl2::tp-set key v s) rom) (s14-m1-retained-winner s rom))))
 :hints (("Goal" :in-theory (union-theories '(s14-m1-terminal-max-entry s14-m1-finish-effects s14-m1-final-best
              s14-m1-retained-winner s14-m1-state-field-of-update) (theory 'minimal-theory))
             :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-m1-final-dispatch-uses-the-old-plan
 (implies (and (s14-m1-terminal-max-entry s) (not (s14-effect-m1-clear-p packet)))
   (and (equal (mv-nth 1 (acl2::tp-dispatch rom packet edge s)) (s14-m1-finish-effects s rom))
        (equal (mv-nth 2 (acl2::tp-dispatch rom packet edge s)) (list (acl2::tp-get :tape s) (s14-m1-retained-winner s rom)))))
 :hints (("Goal" :use (s14-original-last-maximum-store-reads-the-retained-winner-and-commits-its-tape)
   :in-theory (union-theories '(s14-effect-m1-clear-p s14-m1-terminal-max-entry acl2::tp-dispatch mv-nth
         (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-original-terminal-cycle-emits-exactly-the-two-stores-and-winning-read
 (implies (and (eql (car pins) 1) (not (acl2::tp-get :tx s)) (not (s14-effect-m1-clear-p (s14-m1-received-frame s)))
               (s14-m1-terminal-max-entry s))
   (and (equal (mv-nth 1 (acl2::tp-cycle pins edge rom s)) (s14-m1-finish-effects s rom))
        (equal (mv-nth 2 (acl2::tp-cycle pins edge rom s)) (list (acl2::tp-get :tape s) (s14-m1-retained-winner s rom)))))
 :hints (("Goal" :use ((:instance s14-m1-final-dispatch-uses-the-old-plan
      (packet (s14-m1-received-frame s))
      (s (acl2::tp-set :partial (mv-nth 1 (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s)))
            (acl2::tp-set :rx (acl2::tp-rx (cadr pins) (acl2::tp-get :rx s)) s)))))
    :in-theory (union-theories '(acl2::tp-cycle s14-m1-state-field-of-update s14-original-terminal-max-fields-after-parser-update
       s14-m1-received-frame mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
