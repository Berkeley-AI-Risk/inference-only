; Derive the reached tape frame directly from the accepted operation and elapsed clocks.
(in-package "SV")
(include-book "fitted-trained-attention-norm-and-exp-issue" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-issue-countdown (n) (if (zp n) 0 (1+ (ts-issue-countdown (1- n))))))

(local (defthmd ts-issue-an-indexed-source-history-includes-all-shorter-prefixes
 (implies (and (natp k) (natp n) (<= k n) (ts-issue-indexed-contacts-p n pins prior))
   (ts-issue-indexed-contacts-p k pins prior))
 :hints (("Goal" :induct (ts-issue-countdown n)
     :in-theory (union-theories '((:induction ts-issue-countdown) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((equal k n))
    :expand ((ts-issue-indexed-contacts-p n pins prior))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-issue-indexed-contacts-p n pins prior) (ts-issue-indexed-contacts-p k pins prior))
    :in-theory (union-theories '(natp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-an-operand-qualified-history-includes-each-shorter-prefix
 (implies (and (natp k) (natp n) (<= k n) (ts-exp-contacts-p (ts-fb-ticks n 0 pins) prior))
   (ts-exp-contacts-p (ts-fb-ticks k 0 pins) prior))
 :hints (("Goal" :use (ts-issue-an-indexed-source-history-includes-all-shorter-prefixes
      ts-issue-indexed-operands-agree-with-the-qualified-list-history
      (:instance ts-issue-indexed-operands-agree-with-the-qualified-list-history (n k)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-accepted-launch-supplies-the-tape-and-idle-sampler
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p 520 pins start))
    (and (ts-lpos-tape-p cached limit pins start (ts-lpos-model-prefix cached 0 nil tape) tape)
         (ts-lpos-tape-snapshot-p cached limit start tape)
         (equal (svex-eval (ts-control-phase-form) (ts-qn-env (nth 0 pins) start)) 0))))
 :hints (("Goal" :use (
     (:instance ts-lpos-an-accepted-step-with-ready-arithmetic-enters-at-the-cached-tape-position
        (ram (ts-lpos-model-prefix cached 0 nil tape)))
     (:instance ts-tailphase-an-accepted-serial-step-begins-with-the-physical-sampler-idle (q (nth 0 pins))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-launched-state) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-accepted-launch-has-the-initial-fitted-coordinate
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (coord (ts-run-initial cached limit)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (equal coord (ts-body-current history start)) (ts-body-canonical-active-p coord))))
 :hints (("Goal" :use (
     ts-issue-the-request-entry-has-legal-start-and-limit
     (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
     (:instance ts-run-decoded-step-establishes-the-model-coordinate (pins history)))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit ts-lpos-launched-state)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-empty-prefix-has-no-control-obligations
 (and (ts-run-before-head-p coord (ts-fb-ticks 0 0 pins))
      (ts-run-contacts-p (ts-fb-ticks 0 0 pins) prior))
 :hints (("Goal" :expand ((ts-fb-ticks 0 0 pins))
   :in-theory (union-theories '(ts-run-before-head-p ts-run-contacts-p endp (:e endp) (:e zp))
      (theory 'minimal-theory))))))

(defthmd ts-issue-an-accepted-request-reaches-the-tape-entry-at-each-completed-position-prefix
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (model (ts-lpos-model-prefix cached 0 nil tape))
        (k (ts-lpos-prefix-clock cached (- pos cached))))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (unsigned-byte-p 7 pos) (<= cached pos) (<= pos limit)
                (natp k) (natp n) (<= k n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start)
                (ts-nc-live-window-p (+ k 520) pins start))
   (ts-lpos-tape-p pos limit (nthcdr k pins) (ts-mp-state-at k pins start)
          (ts-lpos-model-prefix (- pos cached) cached model tape) tape)))
 :hints (("Goal" :cases ((equal (ts-lpos-prefix-clock cached (- pos cached)) 0))
   :use (
    ts-issue-the-request-entry-has-legal-start-and-limit
    ts-issue-the-accepted-launch-supplies-the-tape-and-idle-sampler
    (:instance ts-issue-the-accepted-launch-has-the-initial-fitted-coordinate
       (history (ts-fb-ticks (ts-lpos-prefix-clock cached (- pos cached)) 0 pins)))
    (:instance ts-issue-the-empty-prefix-has-no-control-obligations
       (coord (ts-run-initial cached (ts-lpos-request-limit regs)))
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-issue-an-operand-qualified-history-includes-each-shorter-prefix
       (k (ts-lpos-prefix-clock cached (- pos cached))) (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-issue-an-accepted-step-reaches-the-exact-prefix-coordinate-from-earlier-operands
       (n (ts-lpos-prefix-clock cached (- pos cached))))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (+ 520 (ts-lpos-prefix-clock cached (- pos cached)))) (i 520)
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-issue-the-tape-snapshot-supplies-each-reached-position
       (start cached) (limit (ts-lpos-request-limit regs)) (prior (ts-lpos-launched-state rst rx prior))
       (ram (ts-lpos-model-prefix cached 0 nil tape)) (coord (ts-run-initial cached (ts-lpos-request-limit regs)))))
    :in-theory (union-theories '(posp natp acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
      (:e natp) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
