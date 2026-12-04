(in-package "SV")
(include-book "native-public-known-cells" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-mode-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-parked-cursor-fields*
  '(("fault" ("core" . "fault") 1) ("pc" ("core" . "pc") 8)
    ("age" ("core" . "age") 7) ("i" ("core" . "weight_ii") 9)
    ("j" ("core" . "weight_jj") 8) ("k" ("core" . "kk") 3)))

(defund s14-parked-cursor-guard ()
  (b* ((busy (s14-public-previous-term '("busy" "busy_Z" 1)))
       (permit (s14-public-pre-contact "chip/service/n216_7")))
    (svex-rewrite-top
      (svex-call '? (list (s14-public-limit-term 1 (svex-var "service_rst_n"))
        (svex-call '? (list permit (s14-public-bit-difference busy 1) 1)) 1)))))

(defund s14-parked-cursor-expected (row)
  (b* ((prior (s14-public-previous-term row))
       (permit (s14-public-pre-contact "chip/service/n216_7"))
       (start (s14-public-real-front-control :start))
       (on-launch (if (equal (car row) "fault") prior 0)))
    (svex-rewrite-top
      (svex-call '? (list (s14-public-limit-term 1 (svex-var "service_rst_n"))
        (svex-call '? (list permit (svex-call '? (list start on-launch prior)) 0)) 0)))))

(defund s14-parked-cursor-actual (row)
  (svex-call '? (list (s14-parked-cursor-guard)
    (s14-public-risen-term row) (s14-parked-cursor-expected row))))

(local
 (defthmd s14-selected-parked-branch
   (implies (equal (svex-eval guard env) 1)
     (equal (svex-eval (svex-call '? (list guard actual expected)) env)
            (svex-eval actual env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))

(local
 (defthmd s14-parked-cursor-selects-the-real-clock
   (implies (equal (svex-eval (s14-parked-cursor-guard) env) 1)
     (equal (svex-eval (s14-parked-cursor-actual row) env)
            (svex-eval (s14-public-risen-term row) env)))
   :hints (("Goal" :in-theory (union-theories '(s14-parked-cursor-actual
                  s14-selected-parked-branch) (theory 'minimal-theory))
      :do-not-induct t))))

(defun s14-certify-parked-cursor-field (row name)
  (declare (xargs :mode :program))
  (b* ((actual (s14-parked-cursor-actual row))
       (expected (s14-parked-cursor-expected row))
       (diff (s14-public-bit-difference actual expected))
       (receipt (s14-public-proof-for-difference diff *s14-native-public-known-input-masks*)))
    `(defthmd ,name
         (implies (and (equal (svex-eval (s14-parked-cursor-guard) env) 1)
                (svex-env-boolmasks-ok env *s14-native-public-known-input-masks*))
           (equal (svex-eval (s14-public-risen-term ',row) env)
                  (svex-eval (s14-parked-cursor-expected ',row) env)))
         :hints (("Goal"
            :use ((:instance s14-parked-cursor-selects-the-real-clock (row ',row))
                  (:instance s14-public-verified-outputs-agree
                      (lhs (s14-parked-cursor-actual ',row))
                      (rhs (s14-parked-cursor-expected ',row))
                      (masks *s14-native-public-known-input-masks*) (proof ',receipt)))
            :in-theory (union-theories '((:e s14-parked-cursor-actual)
                  (:e s14-parked-cursor-expected) (:e s14-public-bit-difference)
                  (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                 (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-certify-parked-cursor-field (nth 0 *s14-parked-cursor-fields*) 's14-parked-cursor-fault-transition)))
(make-event (value (s14-certify-parked-cursor-field (nth 1 *s14-parked-cursor-fields*) 's14-parked-cursor-pc-transition)))
(make-event (value (s14-certify-parked-cursor-field (nth 2 *s14-parked-cursor-fields*) 's14-parked-cursor-age-transition)))
(make-event (value (s14-certify-parked-cursor-field (nth 3 *s14-parked-cursor-fields*) 's14-parked-cursor-i-transition)))
(make-event (value (s14-certify-parked-cursor-field (nth 4 *s14-parked-cursor-fields*) 's14-parked-cursor-j-transition)))
(make-event (value (s14-certify-parked-cursor-field (nth 5 *s14-parked-cursor-fields*) 's14-parked-cursor-k-transition)))
