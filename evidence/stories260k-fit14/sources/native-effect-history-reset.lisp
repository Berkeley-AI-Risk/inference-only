(in-package "SV")
(include-book "native-reset-trace" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-compulsory-reset-record-clears-both-observer-fields
  (b* ((cold (s14-native-cold powerup))
       ((mv & pre post) (s14-native-observed-rise cold '(0 1))))
    (equal (s14-physical-record pre post 0 nil)
           (list '(((:uart-tx . 1)) ((:reset))) nil)))
  :hints (("Goal"
    :use ((:instance s14-physical-reset-sampling-emits-the-authenticated-record
                     (edge 0) (ghost nil)))
    :in-theory (union-theories
       '(s14-physical-record s14-native-contact-snapshots
         car-cons cdr-cons mv-nth (:e mv-nth) (:e zp) (:e binary-+))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-literal-board-reset-tail-is-the-post-reset-physical-history
  (let* ((cold (s14-native-cold powerup))
         (after (mv-nth 0 (s14-native-observed-rise cold '(0 1))))
         (records (acl2::stories260k-board-run-from-reset powerup history)))
    (and (equal (car records) '(((:uart-tx . 1)) ((:reset))))
         (equal (cdr records) (s14-physical-history history after nil 1))))
  :hints (("Goal"
    :use (s14-compulsory-physical-reset-is-the-first-inference-only-record
          s14-compulsory-reset-record-clears-both-observer-fields)
    :expand ((s14-physical-history (cons '(0 1) history)
                                   (s14-native-cold powerup) nil 0))
    :in-theory (union-theories
       '(acl2::stories260k-board-run-from-reset endp car-cons cdr-cons
         mv-nth (:e mv-nth) (:e zp) (:e binary-+))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
