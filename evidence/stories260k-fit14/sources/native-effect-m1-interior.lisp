(in-package "SV")
(include-book "native-effect-m1-commands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(defund s14-effect-m1-interior-age-p (n)
 (and (not (equal n 0)) (not (equal n 1)) (not (equal n 2)) (not (equal n 7)) (not (equal n 127))))
(local (defthmd s14-original-engine-interior-slot
 (let ((age (nfix (acl2::tp-get :age s))))
  (implies (s14-effect-m1-interior-age-p age)
    (equal (acl2::tp-engine rom s) (list (acl2::tp-set :age (1+ age) s) nil nil))))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-m1-interior-age-p acl2::tp-engine acl2::tp-slot nfix zp
      (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-original-dispatch-inside-an-active-slot
 (let ((age (nfix (acl2::tp-get :age s))))
  (implies (and (s14-effect-m1-interior-age-p age) (acl2::tp-get :plan s) (not (s14-effect-m1-clear-p packet)))
    (equal (acl2::tp-dispatch rom packet edge s) (list (acl2::tp-set :age (1+ age) s) nil nil))))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-dispatch s14-effect-m1-clear-p s14-original-engine-interior-slot)
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-effect-the-original-interior-reference-clock-only-advances-the-slot-age
 (let* ((age (nfix (acl2::tp-get :age s))) (cycle (acl2::tp-cycle pins edge rom s)) (next (mv-nth 0 cycle)))
  (implies (and (eql (car pins) 1) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
           (not (s14-effect-m1-clear-p (s14-m1-received-frame s))) (s14-effect-m1-interior-age-p age))
     (and (equal (mv-nth 1 cycle) nil) (equal (mv-nth 2 cycle) nil) (equal (acl2::tp-get :age next) (1+ age))
          (equal (acl2::tp-get :owner next) (acl2::tp-get :owner s)) (equal (acl2::tp-get :txn next) (acl2::tp-get :txn s))
          (equal (acl2::tp-get :plan next) (acl2::tp-get :plan s)) (equal (acl2::tp-get :index next) (acl2::tp-get :index s)))))
 :hints (("Goal" :use ((:instance s14-original-dispatch-inside-an-active-slot
      (packet (s14-m1-received-frame s))
      (s (acl2::tp-set :partial (mv-nth 1 (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s)))
            (acl2::tp-set :rx (acl2::tp-rx (cadr pins) (acl2::tp-get :rx s)) s)))))
    :in-theory (union-theories '(acl2::tp-cycle s14-m1-state-field-of-update s14-m1-received-frame
       mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
