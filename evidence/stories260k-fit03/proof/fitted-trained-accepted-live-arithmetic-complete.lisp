; Derive every live operand from the accepted request and its earlier clocks.
(in-package "SV")
(include-book "fitted-trained-reached-swiglu-issues" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))

(local (defthmd ts-lpos-entry-domains
 (implies (ts-lpos-entry-p ell pos limit pins prior ram tape)
    (and (unsigned-byte-p 3 ell) (< ell 5) (natp ell) (unsigned-byte-p 7 pos) (natp pos)
         (unsigned-byte-p 7 limit) (<= pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-entry-p ts-midrms-domain acl2::unsigned-byte-p-forward natp
    (:e member-equal)) (theory 'minimal-theory))))))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-accepted-coordinate-at-zero-before-any-body-operands
 (let ((start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (equal (ts-body-state (ts-mp-env-at 0 pins start)) (ts-run-initial cached limit))
         (ts-body-canonical-active-p (ts-run-initial cached limit)))))
 :hints (("Goal" :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
      (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
      (:instance ts-run-decoded-step-establishes-the-model-coordinate (pins (list (nth 0 pins)))))
   :expand ((:free (st) (ts-mp-state-at 0 pins st)))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit ts-lpos-launched-state
        ts-mp-env-at ts-body-current ts-qn-env car-cons cdr-cons (:e equal) (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-each-reached-in-layer-site-has-the-required-arithmetic-operands
 (let* ((clock (ts-issue-layer-clock-of-site pc row col pos))
        (env (ts-mp-env-at clock pins prior)))
  (implies (and (member-equal pc '(8 48 52 65 76 82))
                (ts-issue-site-geometry-p pc row col 0 pos)
                (ts-lpos-entry-p ell pos limit pins prior ram tape)
                (ts-nc-live-window-p (1+ clock) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
      ts-lpos-entry-domains
      ts-issue-a-reached-attention-normalization-row-has-its-original-divisor
      (:instance ts-issue-a-reached-attention-exponential-has-its-original-score-difference (head row))
      ts-issue-the-attention-division-uses-the-completed-probability-and-value-clocks
      ts-issue-the-feedforward-normalization-divisor-uses-the-reached-layer
      (:instance ts-issue-the-swiglu-issue-operands-come-from-the-reached-layer (slot 9))
      (:instance ts-issue-the-swiglu-issue-operands-come-from-the-reached-layer (slot 58)))
   :in-theory (union-theories '(ts-issue-layer-clock-of-site ts-issue-site-geometry-p ts-cell-coordinates-p ts-rwalk-domain
      ts-lprob-scale-span unsigned-byte-p integer-range-p natp member-equal
      acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
      (:e natp) (:e equal) (:e binary-+) (:e expt) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-accepted-live-request-supplies-its-in-layer-arithmetic-source-operands
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (env (ts-mp-env-at n pins start)) (s (ts-body-state env))
        (pc (nth 2 s)))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (posp n) (< n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
                 (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start) (ts-nc-live-window-p (1+ n) pins start)
                 (ts-issue-variable-site-p pc (nth 3 s)) (not (equal pc 96)))
     (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
      ts-issue-the-accepted-live-request-supplies-the-frame-for-an-in-layer-source-clock
      (:instance ts-issue-each-reached-in-layer-site-has-the-required-arithmetic-operands
        (pc (nth 2 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
        (row (nth 4 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
        (col (nth 5 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
        (ell (nth 7 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
        (pos (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
        (limit (nth 9 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
        (pins (nthcdr (ts-issue-layer-start-clock cached
           (nth 7 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
           (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))) pins))
        (prior (ts-mp-state-at (ts-issue-layer-start-clock cached
           (nth 7 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
           (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
           pins (ts-lpos-launched-state rst rx prior)))
        (ram (ts-issue-layer-start-reference cached
           (nth 7 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
           (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))) tape))))
   :in-theory (union-theories '(ts-issue-variable-site-p ts-issue-site-geometry-p member-equal (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-issue-countdown (n) (if (zp n) 0 (1+ (ts-issue-countdown (1- n))))))

(defthmd ts-issue-the-next-accepted-live-edge-derives-both-arithmetic-source-checks
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (env (ts-mp-env-at n pins start)))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (natp n) (< n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
                 (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start) (ts-nc-live-window-p (1+ n) pins start))
     (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :cases ((equal n 0))
   :use (
     ts-issue-every-elapsed-qualified-prefix-ends-at-a-canonical-pre-scoring-clock
     ts-issue-accepted-coordinate-at-zero-before-any-body-operands
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (1+ n)) (i n) (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-issue-ordinary-pre-scoring-clocks-need-no-numerical-source-hypotheses
       (env (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
     ts-issue-the-accepted-live-request-supplies-its-in-layer-arithmetic-source-operands
     ts-issue-the-accepted-request-establishes-the-final-normalizer-operand)
   :in-theory (union-theories '(posp natp ts-issue-variable-site-p ts-run-initial nth member-equal car-cons cdr-cons
      (:e natp) (:e equal) (:e zp) (:e binary-+) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-every-accepted-live-prefix-derives-the-arithmetic-source-contacts
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs)))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (natp n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                 (ts-nc-live-window-p n pins start))
     (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start)))
 :hints (("Goal" :induct (ts-issue-countdown n)
   :in-theory (union-theories '((:induction ts-issue-countdown) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
          (i (1- n)) (prior (ts-lpos-launched-state rst rx prior)))
       (:instance ts-issue-the-next-accepted-live-edge-derives-both-arithmetic-source-checks (n (1- n)))
       (:instance ts-issue-only-the-newly-reached-clock-needs-an-operand-proof
          (i (1- n)) (prior (ts-lpos-launched-state rst rx prior))))
    :in-theory (union-theories '(natp posp zp acl2::unicity-of-0 fix-of-number acl2::fix acl2::fold-consts-in-+ (:e zp) (:e natp) (:e binary-+) (:e equal) (:e <))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-fb-ticks n 0 pins) (ts-fb-ticks 0 0 pins))
    :in-theory (union-theories '(natp zp ts-exp-contacts-p endp (:e endp) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-an-accepted-uncancelled-pre-scoring-prefix-supplies-the-serial-controls
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (history (ts-fb-ticks n 0 pins)))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (natp n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                 (ts-nc-live-window-p n pins start))
     (ts-link-core-history-p (cons (list rst rx) history) prior)))
 :hints (("Goal" :cases ((equal n 0)) :use (
      ts-issue-every-accepted-live-prefix-derives-the-arithmetic-source-contacts
      ts-issue-an-accepted-step-reaches-the-exact-prefix-coordinate-from-earlier-operands
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-tailserial-a-decoded-step-supplies-every-pre-scoring-clock-to-the-packet-parser
         (pins (ts-fb-ticks n 0 pins))))
   :expand ((ts-fb-ticks 0 0 pins))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit ts-lpos-launched-state
       ts-run-accepted-step-p posp natp (:e natp) (:e zp) (:e integerp) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-an-accepted-live-step-commits-its-fresh-sample-without-operand-assumptions
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit)) (rom (acl2::stories260k-fixed-rom))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset history reset))
        (last-edge (ts-mp-env-at (1- end) pins start)) (out (ts-mp-state-at end pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-nc-live-window-p end pins start))
   (and (equal (svex-eval (ts-cdf-commit-form) last-edge) 1)
        (equal (svex-eval (ts-lpos-tape-write-contact) last-edge) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) last-edge) (ts-last-stored-generator out))
               (acl2::ts-fresh-sample rom tape words))
        (equal (ts-last-stored-seed out)
               (ts-last-stored-seed (ts-mp-state-at (ts-lpos-request-draw-clock cached limit) pins start))))))
 :hints (("Goal" :use (
      ts-lpos-an-accepted-live-step-with-defined-arithmetic-operands-commits-the-fresh-sample
      (:instance ts-issue-the-request-entry-has-legal-start-and-limit
         (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
      (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
      (:instance ts-issue-every-accepted-live-prefix-derives-the-arithmetic-source-contacts
         (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))
         (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
         (n (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
   :in-theory (union-theories '(ts-lpos-request-commit-clock ts-lpos-request-before-scoring-clock
      posp natp (:type-prescription ts-lpos-request-projection-clock)
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::fold-consts-in-+
      (:e integerp) (:e equal) (:e binary-+) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
