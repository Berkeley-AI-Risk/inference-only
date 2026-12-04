; Match the physical iterative controls to the idle state before ISSUE.
(in-package "SV")

(include-book "native-joint-arithmetic-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-iterative-windows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-v2-four-fitted-slow-control-rows-are-the-issue-status-rows
   (let ((fields (s14-iterative-writeback-fields rootp)))
     (implies (booleanp rootp)
       (and (equal (cdar (s14-slow-projected-control-rows rootp :busy)) (cdar fields))
            (equal (cdar (s14-slow-projected-control-rows rootp :valid))
                   (cdr (nth (if rootp 5 8) fields))))))
   :hints (("Goal" :cases ((equal rootp t))
     :in-theory (union-theories '(booleanp (:e s14-iterative-writeback-fields)
           (:e s14-slow-projected-control-rows) (:e nth) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-v2-prior-slow-control-projection-is-the-same-register-word
   (implies (natp (caddr field))
     (equal (svex-eval (s14-public-previous-term field) prior)
            (s14-scratch-base-register-word field prior)))
   :hints (("Goal"
     :in-theory (enable s14-public-previous-term s14-public-limit-term
                        s14-scratch-base-register-word svex-eval svexlist-eval
                        svex-apply svex-kind svex-quote->val)))))

(defthmd s14-v2-original-age-two-has-both-iterative-engines-idle
  (implies (and (booleanp rootp) (equal (nth 3 (m5d-vg-cursor-view prior)) 2)
                (s14-joined-arithmetic-state-p prior ref))
    (s14-reached-iterative-idle-p rootp prior))
  :hints (("Goal" :cases ((equal rootp t))
    :use (s14-v2-four-fitted-slow-control-rows-are-the-issue-status-rows
          (:instance s14-v2-prior-slow-control-projection-is-the-same-register-word
             (field (car (s14-slow-projected-control-rows rootp :busy))))
          (:instance s14-v2-prior-slow-control-projection-is-the-same-register-word
             (field (car (s14-slow-projected-control-rows rootp :valid)))))
    :in-theory (union-theories '(s14-joined-arithmetic-state-p s14-iterative-controls-match-source-cursor-p
           acl2::m5d-slow-model-cursor-status acl2::m5d-slow-age-status
           s14-fitted-slow-control-view s14-reached-iterative-idle-p s14-iterative-prior-register-view
           s14-iterative-valid-view s14-read-prior-arithmetic-fields s14-scratch-base-register-word
           booleanp (:e s14-iterative-writeback-fields) (:e s14-slow-projected-control-rows)
           nth (:e zp) (:e binary-+) (:e equal) (:e natp) (:e nth) (:e <) (:e endp)
           car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
