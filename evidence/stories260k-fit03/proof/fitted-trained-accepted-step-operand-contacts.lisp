; Derive handshake and retirement contacts from the issued arithmetic operands.
(in-package "SV")
(include-book "fitted-trained-tape-command-updates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd ts-lpos-the-trimmed-clock-history-starts-at-the-first-input
 (implies (posp n)
   (equal (car (ts-fb-ticks n 0 pins)) (nth 0 pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n 0 pins))
  :in-theory (union-theories '(posp zp car-cons (:e zp) (:e equal)) (theory 'minimal-theory))))))


(local (defthmd ts-lpos-the-initial-safe-flags-are-visible-in-the-engine-contacts
 (implies (ts-fp-safe-p prior) (ts-div-flags-at-p pins prior))
 :hints (("Goal" :use ((:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (car pins))))
  :in-theory (union-theories '(ts-div-flags-at-p ts-qn-env) (theory 'minimal-theory))))))
(local (defthmd ts-lpos-the-initial-idle-lookup-is-visible-in-the-engine-contacts
 (implies (ts-dual-lut-ready-p prior) (ts-exp-initial-p pins prior))
 :hints (("Goal" :use ((:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p (car pins))))
   :in-theory (union-theories '(ts-exp-initial-p ts-exp-state-ready-p ts-dual-lut-idle ts-qn-env
      unsigned-byte-p integer-range-p bitp (:e expt) (:e <) (:e bitp) (:e equal) (:e integerp)) (theory 'minimal-theory))))))
(local (defthmd ts-lpos-an-accepted-step-starts-with-both-model-engines-and-lookup-ready
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (clock (ts-lpos-request-before-scoring-clock cached limit))
        (history (ts-fb-ticks clock 0 pins)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
   (and (ts-body-canonical-active-p (ts-run-initial cached limit))
        (ts-run-before-head-p (ts-run-initial cached limit) history)
        (equal (ts-body-current history start) (ts-run-initial cached limit))
        (ts-iter-engines-match-p history start)
        (ts-div-flags-at-p history start)
        (ts-exp-at-p history start))))
 :hints (("Goal" :use (
    (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
    (:instance ts-lpos-the-sampled-clock-prefix-stays-before-scoring (limit (ts-lpos-request-limit regs)))
    (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
    (:instance ts-run-decoded-step-establishes-the-model-coordinate
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-iter-both-idle-engines-match-the-entry-from-the-decoded-step
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-lpos-the-initial-safe-flags-are-visible-in-the-engine-contacts
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-lpos-the-initial-idle-lookup-is-visible-in-the-engine-contacts
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-exp-idle-response-at-step-establishes-the-lookup-invariant
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))))
  :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
       ts-lpos-launched-state ts-iter-initial-engines-p ts-lpos-the-trimmed-clock-history-starts-at-the-first-input
       bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp) (:e equal)
       car-cons cdr-cons (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-lpos-the-accepted-step-derives-arithmetic-handshakes-from-the-issued-operands
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (history (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-exp-contacts-p history start))
    (ts-iter-contacts-p history start)))
 :hints (("Goal" :use (ts-lpos-an-accepted-step-starts-with-both-model-engines-and-lookup-ready
     (:instance ts-exp-the-issued-source-operands-suffice-through-the-pre-scoring-program
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)) (s (ts-run-initial cached (ts-lpos-request-limit regs))))
     (:instance ts-div-the-five-variable-sources-suffice-through-every-pre-scoring-clock
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)) (s (ts-run-initial cached (ts-lpos-request-limit regs)))))
   :in-theory (theory 'minimal-theory)
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lpos-an-accepted-live-step-with-defined-arithmetic-operands-commits-the-fresh-sample
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit)) (rom (acl2::stories260k-fixed-rom))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset history reset))
        (last-edge (ts-mp-env-at (1- end) pins start)) (out (ts-mp-state-at end pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-exp-contacts-p (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins) start)
        (ts-nc-live-window-p end pins start))
   (and (equal (svex-eval (ts-cdf-commit-form) last-edge) 1)
        (equal (svex-eval (ts-lpos-tape-write-contact) last-edge) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) last-edge) (ts-last-stored-generator out))
               (acl2::ts-fresh-sample rom tape words))
        (equal (ts-last-stored-seed out)
               (ts-last-stored-seed (ts-mp-state-at (ts-lpos-request-draw-clock cached limit) pins start))))))
 :hints (("Goal" :use ((:instance ts-lpos-the-accepted-step-derives-arithmetic-handshakes-from-the-issued-operands
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     ts-lpos-an-accepted-live-step-with-ready-engine-contacts-commits-the-fresh-sample)
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
