(in-package "SV")
(include-book "service" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(defthmd s14-m1-state-field-of-update
 (equal (acl2::tp-get a (acl2::tp-set b v s))
        (if (equal a b) v (acl2::tp-get a s)))
 :hints (("Goal" :induct (put-assoc-equal b v s)
     :in-theory (enable acl2::tp-get acl2::tp-set assoc-equal put-assoc-equal))))
(defund s14-m1-start-reply (descriptor)
 (if descriptor (list (acl2::tp-frame 90 (car descriptor) (cadr descriptor)) 0) nil))
(local (defthm s14-m1-first-of-cons
 (equal (mv-nth 0 (cons a b)) a) :hints (("Goal" :in-theory (enable mv-nth)))))
(local (defthmd s14-m1-reply-sets-the-entire-transmitter
 (equal (acl2::tp-get :tx (acl2::tp-reply kind token s))
        (s14-m1-start-reply (list kind token)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-reply s14-m1-state-field-of-update
              s14-m1-start-reply car-cons cdr-cons) (theory 'minimal-theory))))))
(defund s14-m1-slot-tx (rom s)
 (if (zp (nfix (acl2::tp-get :age s)))
     (acl2::tp-transaction (acl2::tp-decode (car (acl2::tp-get :plan s)) (nfix (acl2::tp-get :index s)))
                     (acl2::tp-get :ram s) rom (acl2::tp-get :tape s))
   (acl2::tp-get :txn s)))
(defund s14-m1-terminal-edge (rom s)
 (and (equal (nfix (acl2::tp-get :age s)) (1- (acl2::tp-slot (car (s14-m1-slot-tx rom s)))))
      (equal (1+ (nfix (acl2::tp-get :index s))) (acl2::tp-count (car (acl2::tp-get :plan s))))
      (endp (cdr (acl2::tp-get :plan s)))))
(defund s14-m1-terminal-winner (rom s)
 (let* ((tx (s14-m1-slot-tx rom s)) (ram (acl2::tp-write (nth 2 tx) (nth 3 tx) (acl2::tp-get :ram s))))
   (acl2::tp-read '(:winner) ram rom (acl2::tp-get :tape s))))
(defthmd s14-m1-engine-can-start-only-the-terminal-token-reply
 (equal (acl2::tp-get :tx (mv-nth 0 (acl2::tp-engine rom s)))
        (if (s14-m1-terminal-edge rom s)
            (s14-m1-start-reply (list 129 (s14-m1-terminal-winner rom s)))
          (acl2::tp-get :tx s)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-engine s14-m1-slot-tx s14-m1-terminal-edge
        s14-m1-terminal-winner s14-m1-state-field-of-update s14-m1-reply-sets-the-entire-transmitter
        mv-nth (:e zp) (:e mv-nth) car-cons cdr-cons) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))
(defund s14-m1-dispatch-reply (op tok busy done winner length nonempty)
 (cond ((and (eql op 2) (eql tok 0)) '(130 0))
       (busy (and done (list 129 winner)))
       ((null op) nil)
       ((eq op :malformed) '(207 0))
       ((eql op 0) (list (if (and (< tok 512) (< length 128)) 128 192) 0))
       ((eql op 1) (and (not (and (eql tok 0) nonempty (<= length 128))) '(193 0)))
       (t '(194 0))))
(defund s14-m1-reply-for-packet (rom packet s)
 (s14-m1-dispatch-reply (acl2::tp-kind packet) (acl2::tp-token packet) (acl2::tp-get :plan s)
             (s14-m1-terminal-edge rom s) (s14-m1-terminal-winner rom s)
             (len (acl2::tp-get :tape s)) (consp (acl2::tp-get :tape s))))
(defthmd s14-m1-entire-dispatcher-responds-with-its-decoded-reply
 (implies (not (acl2::tp-get :tx s))
      (equal (acl2::tp-get :tx (mv-nth 0 (acl2::tp-dispatch rom packet edge s)))
             (s14-m1-start-reply (s14-m1-reply-for-packet rom packet s))))
 :hints (("Goal" :use (s14-m1-engine-can-start-only-the-terminal-token-reply)
        :in-theory (union-theories '(acl2::tp-dispatch s14-m1-dispatch-reply
          s14-m1-reply-for-packet s14-m1-reply-sets-the-entire-transmitter
          s14-m1-state-field-of-update s14-m1-engine-can-start-only-the-terminal-token-reply
          (:e s14-m1-start-reply) s14-m1-first-of-cons (:e zp) (:e mv-nth) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defund s14-m1-received-frame (s)
 (mv-let (frame partial) (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))
     (declare (ignore partial)) frame))
(local (defthmd s14-m1-rx-or-prefix-update-preserves-reply-decision
 (implies (member-eq key '(:partial :rx))
          (equal (s14-m1-reply-for-packet rom packet (acl2::tp-set key val s))
                 (s14-m1-reply-for-packet rom packet s)))
 :hints (("Goal" :in-theory (union-theories '(s14-m1-reply-for-packet s14-m1-terminal-edge
        s14-m1-slot-tx s14-m1-terminal-winner s14-m1-state-field-of-update member-equal
        (:e endp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-m1-original-reference-cycle-advances-or-creates-exactly-this-transmitter
 (equal (acl2::tp-get :tx (mv-nth 0 (acl2::tp-cycle pins edge rom s)))
        (cond ((not (eql (car pins) 1)) nil)
              ((acl2::tp-get :tx s) (acl2::tp-tx-advance (acl2::tp-get :tx s)))
              (t (s14-m1-start-reply (s14-m1-reply-for-packet rom (s14-m1-received-frame s) s)))))
 :hints (("Goal" :use ((:instance s14-m1-entire-dispatcher-responds-with-its-decoded-reply
      (packet (s14-m1-received-frame s))
      (s (acl2::tp-set :partial (mv-nth 1 (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s)))
            (acl2::tp-set :rx (acl2::tp-rx (cadr pins) (acl2::tp-get :rx s)) s)))))
     :in-theory (union-theories '(acl2::tp-cycle s14-m1-received-frame
        s14-m1-rx-or-prefix-update-preserves-reply-decision s14-m1-entire-dispatcher-responds-with-its-decoded-reply
        s14-m1-state-field-of-update (:e acl2::tp-reset) (:e acl2::tp-get) (:e member-equal)
        s14-m1-first-of-cons (:e zp) (:e mv-nth) car-cons cdr-cons) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))
