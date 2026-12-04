(in-package "ACL2")
(include-book "routed-service-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun m5ds-commit (rom s)
 (mv-let (next effects commit) (tp-engine rom s) (declare (ignore next effects)) commit))
(local (defthm m5ds-tape-get-set
 (equal (tp-get k (tp-set h v s)) (if (equal h k) v (tp-get k s)))
 :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get tp-set)))))
(defthmd m5ds-reference-running-post-tape-cache-and-serial-owner
 (let ((next (mv-nth 0 (tp-engine rom s))) (commit (m5ds-commit rom s)) (tape (tp-get :tape s)))
  (and (equal (tp-get :tape next) (if commit (append tape (list (cadr commit))) tape))
       (equal (tp-get :cached next) (if commit (len tape) (tp-get :cached s)))
       (implies (not commit) (equal (tp-get :tx next) (tp-get :tx s)))))
 :hints (("Goal" :in-theory (e/d (m5ds-commit tp-engine tp-reply)
    (tp-get tp-set tp-write tp-read tp-reads tp-decode tp-transaction tp-slot tp-count tp-frame nth len)) :do-not-induct t)))
(defthmd m5ds-phase-run-has-old-busy
 (implies (equal (m5ds-phase pins s) :run) (and (tp-get :plan s) (not (tp-get :tx s)) (equal (car pins) 1)))
 :hints (("Goal" :in-theory (e/d (m5ds-phase) (tp-get m5ds-frame tp-kind tp-token)) :do-not-induct t)))
(defthmd m5ds-phase-launch-or-append-is-idle
 (implies (member-eq (m5ds-phase pins s) '(:launch :append))
    (and (not (tp-get :plan s)) (not (tp-get :tx s)) (equal (car pins) 1)))
 :hints (("Goal" :in-theory (e/d (m5ds-phase) (tp-get m5ds-frame tp-kind tp-token)) :do-not-induct t)))
(local (defthm m5ds-nonempty-list-has-positive-length
 (implies (consp x) (< 0 (len x))) :hints (("Goal" :expand ((len x)))) :rule-classes (:rewrite :linear)))
(defthmd m5ds-phase-launch-has-admitted-length
 (implies (equal (m5ds-phase pins s) :launch)
    (and (consp (tp-get :tape s)) (< 0 (len (tp-get :tape s))) (<= (len (tp-get :tape s)) 128)))
 :hints (("Goal" :in-theory (e/d (m5ds-phase) (tp-get m5ds-frame tp-kind tp-token)) :do-not-induct t)))
(defthmd m5ds-phase-append-has-admitted-length
 (implies (equal (m5ds-phase pins s) :append) (< (len (tp-get :tape s)) 128))
 :hints (("Goal" :in-theory (e/d (m5ds-phase) (tp-get m5ds-frame tp-kind tp-token)) :do-not-induct t)))
(defthmd m5ds-phase-idle-has-no-active-plan
 (implies (and (not (and (tp-get :tx s) (tp-get :plan s))) (member-eq (m5ds-phase pins s) '(:sending :idle :append)))
    (not (tp-get :plan s)))
 :hints (("Goal" :in-theory (e/d (m5ds-phase) (tp-get m5ds-frame tp-kind tp-token)) :do-not-induct t)))
(defthmd m5ds-reference-append-and-running-commit-are-the-only-new-tape-words
 (let ((phase (m5ds-phase pins s)) (next (m5ds-next pins edge rom s)) (tape (tp-get :tape s))
       (commit (m5ds-commit rom (m5ds-serial-prepared (cadr pins) s))))
  (equal (tp-get :tape next)
   (cond ((member-eq phase '(:clear :reset)) nil)
         ((equal phase :append) (append tape (list (tp-token (m5ds-frame s)))))
         ((and (equal phase :run) commit) (append tape (list (cadr commit))))
         (t tape))))
 :hints (("Goal" :cases ((member-eq (m5ds-phase pins s) '(:reset :clear)) (equal (m5ds-phase pins s) :run) (equal (m5ds-phase pins s) :launch))
   :use (m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
         m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
         (:instance m5ds-reference-running-post-tape-cache-and-serial-owner (s (m5ds-serial-prepared (cadr pins) s))))
   :in-theory (union-theories '(m5ds-serial-preparation-preserves-original-engine-registers member-eq (:e member-equal) car-cons cdr-cons
       (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))

