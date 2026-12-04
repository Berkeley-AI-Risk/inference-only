(in-package "SV")
(include-book "native-uart-live-owner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-service-tape-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-serial-preparation-keeps-each-terminal-input-state-field
  (and (equal (acl2::tp-get :ram (acl2::m5ds-serial-prepared rx s)) (acl2::tp-get :ram s))
       (equal (acl2::tp-get :tape (acl2::m5ds-serial-prepared rx s)) (acl2::tp-get :tape s))
       (equal (acl2::tp-get :txn (acl2::m5ds-serial-prepared rx s)) (acl2::tp-get :txn s))
       (equal (acl2::tp-get :age (acl2::m5ds-serial-prepared rx s)) (acl2::tp-get :age s))
       (equal (acl2::tp-get :index (acl2::m5ds-serial-prepared rx s)) (acl2::tp-get :index s))
       (equal (acl2::tp-get :plan (acl2::m5ds-serial-prepared rx s)) (acl2::tp-get :plan s)))
  :hints (("Goal"
   :use ((:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers (acl2::k :ram) (acl2::s s) (acl2::rx rx))
         (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers (acl2::k :tape) (acl2::s s) (acl2::rx rx))
         (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers (acl2::k :txn) (acl2::s s) (acl2::rx rx))
         (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers (acl2::k :age) (acl2::s s) (acl2::rx rx))
         (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers (acl2::k :index) (acl2::s s) (acl2::rx rx))
         (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers (acl2::k :plan) (acl2::s s) (acl2::rx rx)))
   :in-theory (union-theories '((:e member-equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-terminal-engine-observation-is-invariant-under-original-rx-and-parser-preparation
  (and (equal (s14-m1-terminal-edge rom (acl2::m5ds-serial-prepared rx s))
              (s14-m1-terminal-edge rom s))
       (equal (s14-m1-terminal-winner rom (acl2::m5ds-serial-prepared rx s))
              (s14-m1-terminal-winner rom s)))
  :hints (("Goal"
   :use (s14-serial-preparation-keeps-each-terminal-input-state-field)
   :in-theory (union-theories '(s14-m1-terminal-edge s14-m1-terminal-winner s14-m1-slot-tx)
                   (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-engine-commit-is-exactly-the-uart-terminal-transaction
  (equal (acl2::m5ds-commit rom s)
         (if (s14-m1-terminal-edge rom s)
           (list (acl2::tp-get :tape s) (s14-m1-terminal-winner rom s)) nil))
  :hints (("Goal"
   :in-theory (union-theories '(acl2::m5ds-commit acl2::tp-engine acl2::tp-reply
               s14-m1-terminal-edge s14-m1-terminal-winner s14-m1-slot-tx
               mv-nth (:e mv-nth) (:e zp) (:e equal) car-cons cdr-cons)
              (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-prepared-original-terminal-commit-supplies-the-literal-uart-winner
 (equal (acl2::m5ds-commit rom (acl2::m5ds-serial-prepared rx s))
        (if (s14-m1-terminal-edge rom s)
            (list (acl2::tp-get :tape s) (s14-m1-terminal-winner rom s)) nil))
 :hints (("Goal"
  :use (s14-serial-preparation-keeps-each-terminal-input-state-field
        s14-terminal-engine-observation-is-invariant-under-original-rx-and-parser-preparation
        (:instance s14-original-engine-commit-is-exactly-the-uart-terminal-transaction
                   (s (acl2::m5ds-serial-prepared rx s))))
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
