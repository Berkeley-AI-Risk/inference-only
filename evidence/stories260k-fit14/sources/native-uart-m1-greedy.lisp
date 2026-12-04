(in-package "SV")
(include-book "native-uart-m1-top" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "engine-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))

(defun s14-m1-v2-literal-effect-history (history records edge rom source)
 (if (endp history) t
  (b* (((mv next effects &) (acl2::tp-cycle (car history) edge rom source)))
    (and (acl2::tp-v2-effects-okp effects (cadr (car records)))
         (s14-m1-v2-literal-effect-history (cdr history) (cdr records) (1+ edge) rom next)))))

(local
 (defthmd s14-effects-and-commits-are-the-two-original-cycle-properties
  (equal (s14-m1-v2-effects-and-commits history records edge rom source)
         (and (acl2::m5d-reference-history-commits-fresh-p history edge rom source)
              (s14-m1-v2-literal-effect-history history records edge rom source)))
  :hints (("Goal" :induct (s14-m1-v2-literal-effect-history history records edge rom source)
    :in-theory (union-theories '(s14-m1-v2-literal-effect-history s14-m1-v2-effects-and-commits
                  acl2::m5d-reference-history-commits-fresh-p endp car-cons cdr-cons)
                              (theory 'minimal-theory))))))

(defthmd s14-exact-board-records-need-only-owner-refinement-and-literal-effect-history
 (b* ((records (acl2::stories260k-board-run-from-reset powerup history))
      (after (s14-public-native-high (s14-native-cold powerup) 0 1))
      (init (acl2::tp-reset)))
   (implies (s14-native-m1-owner-history history after 1 rom init)
     (equal (and (consp records)
                 (equal (car records) '(((:uart-tx . 1)) ((:reset))))
                 (acl2::tp-v2-matches history (cdr records) 1 rom init))
            (s14-m1-v2-literal-effect-history history (cdr records) 1 rom init))))
 :hints (("Goal"
   :use (s14-authentic-board-m1v2-top-reduces-to-the-remaining-effects-and-commit-values
         (:instance acl2::m5d-all-service-commits-from-reset-are-fresh-greedy (acl2::history history) (acl2::rom rom))
         (:instance s14-effects-and-commits-are-the-two-original-cycle-properties
                  (records (cdr (acl2::stories260k-board-run-from-reset powerup history)))
                  (edge 1) (source (acl2::tp-reset))))
   :in-theory (theory 'minimal-theory)
   :do-not '(preprocess) :do-not-induct t)))
