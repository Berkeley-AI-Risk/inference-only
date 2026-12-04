; Turn the checked literal pin induction into the approved V2 record statement.
(in-package "SV")

(include-book "native-joint-v2-prefix-induction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-complete-checked-reset-prefix-supplies-the-approved-fitted-records
  (let ((rom (acl2::stories260k-fixed-rom))
        (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (s14-v2-prefix-selected-history-p :x history rom
               (s14-v2-prefix-after-compulsory-reset powerup))
      (and (consp records)
           (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (acl2::tp-v2-matches history (cdr records) 1 rom (acl2::tp-reset)))))
  :hints (("Goal"
    :use ((:instance s14-v2-prefix-state-starts-at-the-compulsory-fitted-reset
             (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil))
          (:instance s14-v2-joined-prefix-state-and-clock-data-establish-the-exact-effect-history
             (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil)
             (prefix (s14-v2-prefix-after-compulsory-reset powerup)))
          s14-effect-ready-board-satisfies-the-approved-v2-record-statement)
    :in-theory (union-theories '(s14-v2-prefix-after-compulsory-reset
          (:e assoc-equal) (:e natp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
