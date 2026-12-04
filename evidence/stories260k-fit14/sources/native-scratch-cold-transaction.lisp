; Fetch creates the original TP-TRANSACTION. Its destination is retained
; through each issue and wait clock until the genuine TP-ENGINE write.
(in-package "ACL2")

(include-book "native-scratch-cold-cursor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s14-scratch-get-after-put-of-key
 (equal (acl2::tp-get key (put-assoc-equal idx v ram)) (if (equal key idx) v (acl2::tp-get key ram)))
 :hints (("Goal" :induct (put-assoc-equal idx v ram) :in-theory (enable acl2::tp-get)))))

(local (defthmd s14-scratch-get-after-engine-set
 (equal (acl2::tp-get key (acl2::tp-set idx val s)) (if (equal key idx) val (acl2::tp-get key s)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-set s14-scratch-get-after-put-of-key) (theory 'minimal-theory))))))

(defun s14-cold-decoded-destination (s)
 (let ((dec (s14-cold-current-decode s))) (tp-address (cadar dec) (cadr dec))))

(defun s14-cold-latched-destination (s)
 (or (zp (nfix (tp-get :age s))) (equal (nth 2 (tp-get :txn s)) (s14-cold-decoded-destination s))))

(local (defthmd s14-cold-transaction-address-is-the-decoded-destination
 (equal (nth 2 (tp-transaction dec ram rom tape)) (tp-address (cadar dec) (cadr dec)))
 :hints (("Goal" :in-theory (union-theories '(tp-transaction nth (:e nth) (:e zp) (:e equal)
  (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-actual-issued-or-retained-transaction-has-its-decoded-m1-destination
 (implies (s14-cold-latched-destination s)
   (equal (nth 2 (sv::s14-scratch-original-txn rom s)) (s14-cold-decoded-destination s)))
 :hints (("Goal" :in-theory (union-theories '(s14-cold-latched-destination s14-cold-decoded-destination
   s14-cold-current-decode sv::s14-scratch-original-txn s14-cold-transaction-address-is-the-decoded-destination)
  (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-every-original-engine-clock-preserves-the-latched-m1-destination
 (implies (s14-cold-latched-destination s) (s14-cold-latched-destination (mv-nth 0 (tp-engine rom s))))
 :hints (("Goal" :in-theory (union-theories '(s14-cold-latched-destination s14-cold-decoded-destination
  s14-cold-current-decode tp-engine tp-reply s14-scratch-get-after-engine-set
  s14-cold-transaction-address-is-the-decoded-destination mv-nth (:e mv-nth) (:e equal) (:e zp)
  (:e nfix) (:e nth) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-original-write-clock-marks-the-actual-transaction-destination
 (let* ((dst (nth 2 (sv::s14-scratch-original-txn rom s))) (writep (sv::s14-scratch-original-write-clock rom s)))
  (implies (s14-cold-latched-destination s)
   (equal (s14-cold-actual-instruction-markers marks rom s)
          (if (and writep (not (s14-outside-scratch (car dst)))) (s14-mark-word dst marks) marks))))
 :hints (("Goal" :use (s14-actual-issued-or-retained-transaction-has-its-decoded-m1-destination)
  :in-theory (e/d (s14-cold-actual-instruction-markers s14-cold-decoded-destination s14-marks-after-instruction tp-address)
    (s14-outside-scratch s14-mark-word sv::s14-scratch-original-txn sv::s14-scratch-original-write-clock
     s14-cold-current-decode tp-indices s14-cold-latched-destination)) :do-not-induct t)))
