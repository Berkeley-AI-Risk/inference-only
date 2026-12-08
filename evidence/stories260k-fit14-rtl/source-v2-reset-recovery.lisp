(in-package "SV")

(include-book "source-board-v2" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-step-launch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd s260-trace-prefix-list
 (true-listp (s260-observed-trace pins prior fixed edge ghost)) :hints (("Goal" :in-theory (enable s260-observed-trace))))
(defthmd s260-physical-trace-append
 (b* ((at (+ edge (len a))) (next (s260-state-after-pins a prior fixed)) (g (s260-observer-after-pins a prior fixed edge ghost)))
   (implies (natp edge)
    (equal (s260-observed-trace (append a b) prior fixed edge ghost)
       (append (s260-observed-trace a prior fixed edge ghost) (s260-observed-trace b next fixed at g)))))
 :hints (("Goal" :induct (s260-observer-after-pins a prior fixed edge ghost)
     :in-theory (union-theories '(s260-observer-after-pins s260-state-after-pins binary-append len endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :expand ((append a b) (len a) (s260-state-after-pins a prior fixed) (s260-observer-after-pins a prior fixed edge ghost)
     (s260-observed-trace a prior fixed edge ghost) (:free (p pins) (s260-observed-trace (cons p pins) prior fixed edge ghost)))
     :use ((:instance s260-advance-prefix-edge (n (len (cdr a)))))
     :in-theory (union-theories '(nfix natp (:type-prescription len) binary-append endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((s260-observed-trace a prior fixed edge ghost))
     :in-theory (union-theories '(s260-observer-after-pins s260-state-after-pins binary-append len nfix natp unicity-of-0 fix commutativity-of-+ endp atom) (theory 'minimal-theory)))))
(defun s260-record-prefix-induct (a rs edge rom s)
 (if (endp a) (list rs edge s)
   (b* (((mv model & &) (acl2::tp-cycle (car a) edge rom s)))
    (s260-record-prefix-induct (cdr a) (cdr rs) (1+ edge) rom model))))
(defthmd s260-matched-nonempty-record-prefix
 (implies (and (consp a) (equal (len rs) (len a)))
   (and (consp rs) (equal (len (cdr rs)) (len (cdr a)))))
 :hints (("Goal" :expand ((len rs) (len a)))))
(defthmd s260-split-reference-v2-records
 (implies (and (natp edge) (true-listp rs) (equal (len rs) (len a)))
  (equal (acl2::tp-v2-matches (append a b) (append rs rest) edge rom s)
   (and (acl2::tp-v2-matches a rs edge rom s)
        (acl2::tp-v2-matches b rest (+ edge (len a)) rom (s260-reference-after-pins a edge rom s)))))
 :hints (("Goal" :induct (s260-record-prefix-induct a rs edge rom s)
   :in-theory (union-theories '(s260-record-prefix-induct endp atom) (theory 'minimal-theory)))
  ("Subgoal *1/2" :expand ((append a b) (append rs rest) (true-listp rs) (len a) (len rs) (s260-reference-after-pins a edge rom s)
      (acl2::tp-v2-matches a rs edge rom s) (:free (p pins records) (acl2::tp-v2-matches (cons p pins) records edge rom s)))
   :use ((:instance s260-advance-prefix-edge (n (len (cdr a)))) s260-matched-nonempty-record-prefix)
   :in-theory (union-theories '(natp nfix (:type-prescription len) (:e len) (:e car) (:e cdr) endp atom car-cons cdr-cons (:e consp)) (theory 'minimal-theory)))
  ("Subgoal *1/1" :expand ((len a) (len rs) (acl2::tp-v2-matches a rs edge rom s) (true-listp rs) (append a b) (append rs rest) (s260-reference-after-pins a edge rom s))
     :in-theory (union-theories '(natp fix unicity-of-0 commutativity-of-+ (:type-prescription len) (:e len) binary-append acl2::tp-v2-matches (:e consp) endp atom) (theory 'minimal-theory)))))
(defthm stories260k-rtl-v2-traces-compose-at-every-edge-with-the-measured-state-and-owner
 (b* ((at (+ edge (len a))) (next (s260-state-after-pins a prior fixed)) (model (s260-reference-after-pins a edge rom s))
      (g (s260-observer-after-pins a prior fixed edge ghost)) (both (append a b)))
  (implies (natp edge)
   (equal (acl2::tp-v2-matches both (s260-observed-trace both prior fixed edge ghost) edge rom s)
     (and (acl2::tp-v2-matches a (s260-observed-trace a prior fixed edge ghost) edge rom s)
          (acl2::tp-v2-matches b (s260-observed-trace b next fixed at g) at rom model)))))
 :hints (("Goal" :use (s260-physical-trace-append (:instance s260-trace-prefix-list (pins a)) (:instance s260-observed-trace-length (pins a))
    (:instance s260-split-reference-v2-records (rs (s260-observed-trace a prior fixed edge ghost))
      (rest (s260-observed-trace b (s260-state-after-pins a prior fixed) fixed (+ edge (len a)) (s260-observer-after-pins a prior fixed edge ghost)))))
    :in-theory (theory 'minimal-theory))) :rule-classes nil)

(defthmd s260-observe-suffix-across-reset
 (b* ((p (list 0 rx)) ((mv next & &) (s260-instrumented-rise prior p fixed)))
  (implies (natp edge)
   (equal (acl2::tp-v2-matches (cons p tail) (s260-observed-trace (cons p tail) prior fixed edge ghost) edge rom s)
          (acl2::tp-v2-matches tail (s260-observed-trace tail next fixed (1+ edge) nil) (1+ edge) rom (acl2::tp-reset)))))
 :hints (("Goal" :use (stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner
    (:instance s260-v2-reset-cons (pins tail) (state0 s) (records (s260-observed-trace tail (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed)) fixed (1+ edge) nil))))
   :expand ((s260-observed-trace (cons (list 0 rx) tail) prior fixed edge ghost))
   :in-theory (union-theories '(natp nfix mv-nth (:e zp) (:e binary-+) endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-any-sampled-reset-restores-v2-through-the-next-command-prefix
 (b* ((p (list 0 rx)) (seq (cons p tail)))
   (implies (and (natp edge) (bitp rx) (acl2::tp-pins-p tail) (s260-before-accepted-step-p tail (1+ edge) rom (acl2::tp-reset)))
      (acl2::tp-v2-matches seq (s260-observed-trace seq prior fixed edge ghost) edge rom s)))
 :hints (("Goal" :use (s260-reset-command-invariant s260-observe-suffix-across-reset
      (:instance s260-v2-before-step-from-invariant (pins tail) (edge (1+ edge)) (prior (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed)))
           (s (acl2::tp-reset)) (ghost nil) (g nil)))
    :in-theory (union-theories '(natp) (theory 'minimal-theory)))) :rule-classes nil)
(defthm stories260k-rtl-interrupting-any-computation-with-reset-preserves-the-prefix-verdict
 (b* ((at (+ edge (len prefix))) (seq (append prefix (cons (list 0 rx) tail))))
   (implies (and (natp edge) (bitp rx) (acl2::tp-pins-p tail) (s260-before-accepted-step-p tail (1+ at) rom (acl2::tp-reset)))
     (equal (acl2::tp-v2-matches seq (s260-observed-trace seq prior fixed edge ghost) edge rom s)
            (acl2::tp-v2-matches prefix (s260-observed-trace prefix prior fixed edge ghost) edge rom s))))
 :hints (("Goal" :use ((:instance stories260k-rtl-v2-traces-compose-at-every-edge-with-the-measured-state-and-owner
                (a prefix) (b (cons (list 0 rx) tail)))
         (:instance stories260k-rtl-any-sampled-reset-restores-v2-through-the-next-command-prefix
               (edge (+ edge (len prefix))) (prior (s260-state-after-pins prefix prior fixed)) (s (s260-reference-after-pins prefix edge rom s))
               (ghost (s260-observer-after-pins prefix prior fixed edge ghost))))
    :in-theory (union-theories '(natp (:type-prescription len) (:type-prescription acl2::tp-v2-matches)) (theory 'minimal-theory)))) :rule-classes nil)

(defthm stories260k-rtl-raw-board-reset-and-command-recovery-preserve-all-earlier-v2-obligations
 (b* ((pins (s260-expected-service-pins rows 0 0))
      (records (s260-observed-board-trace rows fall-first before-button before-lock powerup))
      (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))
      (earlier (s260-observed-trace prefix prior (s260-source-configuration) 0 nil)))
   (implies (and (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock)
             (equal pins (append prefix (cons (list 0 rx) tail))) (bitp rx) (acl2::tp-pins-p tail)
             (s260-before-accepted-step-p tail (1+ (len prefix)) rom (acl2::tp-reset)))
     (equal (acl2::tp-v2-matches pins records 0 rom state0) (acl2::tp-v2-matches prefix earlier 0 rom state0))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-startup-pins-follow-two-sample-reset
      (:instance stories260k-rtl-interrupting-any-computation-with-reset-preserves-the-prefix-verdict
                (edge 0) (s state0) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))
                (fixed (s260-source-configuration)) (ghost nil)))
    :in-theory (union-theories '(s260-observed-board-trace (:e natp) (:type-prescription len) unicity-of-0 fix)
                              (theory 'minimal-theory)))) :rule-classes nil)
