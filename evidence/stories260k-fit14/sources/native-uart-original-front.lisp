(in-package "SV")
(include-book "board-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-original-front-field-of-tp-set
  (equal (acl2::tp-get key (acl2::tp-set field value s))
         (if (equal key field) value (acl2::tp-get key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s)
                   :in-theory (enable acl2::tp-set acl2::tp-get)))))

(local
 (defthmd s14-packet-producing-a-frame-empties-its-parser
  (implies (mv-nth 0 (acl2::tp-packet byte partial))
    (equal (mv-nth 1 (acl2::tp-packet byte partial)) nil))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-packet mv-nth (:e mv-nth) (:e zp)
                 car-cons cdr-cons) (theory 'minimal-theory))
                :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-not-feeding-a-byte-always-retains-the-original-partial-packet
   (equal (mv-nth 1 (acl2::tp-packet nil partial)) partial)
   :hints (("Goal" :in-theory (union-theories '(acl2::tp-packet mv-nth (:e mv-nth) (:e zp)
                 car-cons cdr-cons) (theory 'minimal-theory))
                :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-pure-engine-prefix-only-changes-original-parser-on-a-commit
  (let ((next (mv-nth 0 (acl2::tp-engine rom s))))
   (and (equal (acl2::tp-get :rx next) (acl2::tp-get :rx s))
        (equal (acl2::tp-get :partial next)
               (if (mv-nth 2 (acl2::tp-engine rom s)) nil (acl2::tp-get :partial s)))))
  :hints (("Goal"
   :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply
           s14-original-front-field-of-tp-set mv-nth (:e mv-nth) (:e zp) (:e equal)
           car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-dispatch-keeps-rx-and-only-clears-partial-on-a-commit
  (let ((next (mv-nth 0 (acl2::tp-dispatch rom frame edge s)))
        (commit (mv-nth 2 (acl2::tp-dispatch rom frame edge s))))
   (implies (implies frame (null (acl2::tp-get :partial s)))
      (and (equal (acl2::tp-get :rx next) (acl2::tp-get :rx s))
           (equal (acl2::tp-get :partial next)
                  (if commit nil (acl2::tp-get :partial s))))))
  :hints (("Goal"
   :use (s14-pure-engine-prefix-only-changes-original-parser-on-a-commit)
   :in-theory (union-theories '(acl2::tp-dispatch acl2::tp-reply s14-original-front-field-of-tp-set
             s14-pure-engine-prefix-only-changes-original-parser-on-a-commit
             (:e acl2::tp-kind) (:e acl2::tp-token) (:e acl2::tp-get) (:e equal)
             mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
           (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-valid-original-packet-produces-the-two-multiple-values
  (and (consp (acl2::tp-packet byte partial)) (consp (cdr (acl2::tp-packet byte partial))))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-packet car-cons cdr-cons (:e consp))
                                               (theory 'minimal-theory))))))

(local
 (defthmd s14-actual-original-engine-produces-three-multiple-values
  (and (consp (acl2::tp-engine rom s)) (consp (cdr (acl2::tp-engine rom s)))
       (consp (cddr (acl2::tp-engine rom s))))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-engine car-cons cdr-cons (:e consp))
                                               (theory 'minimal-theory))))))

(local
 (defthmd s14-actual-original-dispatch-produces-three-multiple-values
  (and (consp (acl2::tp-dispatch rom frame edge s)) (consp (cdr (acl2::tp-dispatch rom frame edge s)))
       (consp (cddr (acl2::tp-dispatch rom frame edge s))))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-dispatch
                         s14-actual-original-engine-produces-three-multiple-values car-cons cdr-cons (:e consp))
                                               (theory 'minimal-theory))))))

(defthmd s14-original-source-receiver-and-parser-advance-by-the-fitted-reference-formula
 (let* ((pins (list rst rx))
        (old (list (acl2::tp-get :rx s) (acl2::tp-get :partial s)))
        (commit (mv-nth 2 (acl2::tp-cycle pins edge rom s)))
        (new (mv-nth 0 (acl2::tp-cycle pins edge rom s))))
   (implies (bitp rst)
     (equal (list (acl2::tp-get :rx new) (acl2::tp-get :partial new))
        (cadr (s14-ref-clear-step old
          (list rst rx (if (acl2::tp-get :tx s) 1 0)
                (if (acl2::tp-get :plan s) 1 0) (if commit 1 0)
                (len (acl2::tp-get :tape s))))))))
 :hints (("Goal"
   :use ((:instance s14-packet-producing-a-frame-empties-its-parser
           (byte (nth 6 (acl2::tp-get :rx s))) (partial (acl2::tp-get :partial s)))
        (:instance s14-original-dispatch-keeps-rx-and-only-clears-partial-on-a-commit
                  (frame (mv-nth 0 (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
                  (s (acl2::tp-set :partial
                       (mv-nth 1 (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s)))
                       (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
   :in-theory (union-theories '(acl2::tp-cycle s14-ref-clear-step
       s14-original-front-field-of-tp-set s14-not-feeding-a-byte-always-retains-the-original-partial-packet
       s14-original-dispatch-keeps-rx-and-only-clears-partial-on-a-commit
       s14-valid-original-packet-produces-the-two-multiple-values
       s14-actual-original-dispatch-produces-three-multiple-values
       (:e acl2::tp-reset) (:e acl2::tp-rx-reset) (:e acl2::tp-get) (:e equal)
       nth bitp (:e bitp) (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-original-front-formula-only-reads-reset-rx-sending-and-done
 (equal (s14-ref-clear-step front (list rst rx sending busy done length))
        (s14-ref-clear-step front (list rst rx sending other-busy done other-length)))
 :hints (("Goal"
   :in-theory (union-theories '(s14-ref-clear-step nth (:e zp) (:e binary-+)
                                      car-cons cdr-cons)
                              (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
