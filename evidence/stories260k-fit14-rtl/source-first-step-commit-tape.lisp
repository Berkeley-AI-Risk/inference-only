(in-package "SV")

(include-book "source-first-step-uart" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The reference updates its tape length and cache count only at commit.

(defthmd s260-reference-engine-tape-and-cache-update-only-on-commit
  (b* (((mv next & commit) (acl2::tp-engine rom s))
       (tape (acl2::tp-get :tape s)))
    (and (equal (acl2::tp-get :tape next) (if commit (append tape (list (cadr commit))) tape))
         (equal (acl2::tp-get :cached next) (if commit (len tape) (acl2::tp-get :cached s)))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply s260-reference-get-after-set
                                       mv-nth (:e zp) (:e binary-+) (:e equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-appending-one-word-increases-the-tape-length
  (equal (len (append tape (list word))) (1+ (len tape)))
  :hints (("Goal" :in-theory (enable len acl2::len-of-append))))

(defthmd s260-reference-running-counts-advance-only-on-commit
  (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s))
       (tape (acl2::tp-get :tape s)))
    (implies (and (consp (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
             (and (equal (acl2::tp-get :tape next) (if commit (append tape (list (cadr commit))) tape))
                  (equal (acl2::tp-get :cached next) (if commit (len tape) (acl2::tp-get :cached s)))
                  (equal (len (acl2::tp-get :tape next)) (if commit (1+ (len tape)) (len tape))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-reference-engine-tape-and-cache-update-only-on-commit
                   (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(s260-receiving-keeps-engine-field
                                       s260-appending-one-word-increases-the-tape-length (:e eq) (:e len) (:e equal)
                                       acl2::commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defund s260-physical-counts-match-reference (prior fixed s)
  (equal (s260-saved-table prior fixed)
         (list (len (acl2::tp-get :tape s)) (nfix (acl2::tp-get :cached s)))))

(defund s260-reference-counts-fit-to-run (s)
  (and (<= (len (acl2::tp-get :tape s)) 128)
       (unsigned-byte-p 8 (nfix (acl2::tp-get :cached s)))))

(defthmd s260-the-reference-counts-still-fit-after-a-noncommitting-clock
  (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (s260-reference-counts-fit-to-run s)
                  (consp (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) (not commit))
             (s260-reference-counts-fit-to-run next)))
  :hints (("Goal" :do-not '(preprocess) :use (s260-reference-running-counts-advance-only-on-commit)
           :in-theory (union-theories '(s260-reference-counts-fit-to-run) (theory 'minimal-theory)))))

; At launch the physical table reflects the command tape and empty cache.

(defthmd s260-the-reference-keeps-cached-when-accepting-a-step
  (b* (((mv ref & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (not (acl2::tp-get :plan s)) (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (equal (acl2::tp-get :cached ref) (acl2::tp-get :cached s))))
  :hints (("Goal" :cases ((acl2::tp-get :tx s)
                         (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
           :use (s260-nonrunning-facts-at-launch
                 (:instance s260-returned-frame-empties-prefix (byte (nth 6 (acl2::tp-get :rx s))) (partial (acl2::tp-get :partial s))))
           :in-theory (union-theories '(s260-reference-coordinate nfix (:e nfix) (:e integerp) (:e <)
                                       (:e unary--) commutativity-of-+ unicity-of-0 fix (:type-prescription len)
                                       s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs
                                       s260-nonrunning-frame s260-nonrunning-actions s260-reference-actions
                                       s260-packet-kind-p acl2::tp-cycle acl2::tp-dispatch
                                       s260-reference-get-after-reply s260-reference-get-after-set
                                       s260-no-byte-keeps-prefix s260-packet-has-two-values
                                       s260-returned-frame-empties-prefix s260-append-length-and-shape
                                       (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
                                       mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len)
                                       member-equal (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom)
                                       car-cons cdr-cons endp atom binary-append len (:e not))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s260-the-first-accepted-step-starts-with-the-reference-counts
  (b* ((fixed (s260-source-configuration)))
    (implies (s260-first-run-origin-p history rx powerup launched running origin)
             (and (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-launch-context-from-reset (rom (s260-trained-tensors)))
                 (:instance s260-first-launch-after-reset-has-no-cached-tokens (rom (s260-trained-tensors)))
                 (:instance s260-command-effects-and-length-on-source
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
                 (:instance s260-nonrunning-facts-at-launch
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-reference-launch-tape-and-serial-prefix
                   (rom (s260-trained-tensors)) (edge (1+ (len history)))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-the-reference-keeps-cached-when-accepting-a-step
                   (rom (s260-trained-tensors)) (edge (1+ (len history)))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-command-invariant s260-command-next-length
                                       s260-reference-counts-fit-to-run s260-physical-counts-match-reference
                                       car-cons cdr-cons (:e unsigned-byte-p) (:e nfix) (:e eql) eql (:e equal))
                                      (theory 'minimal-theory)))))

; Preserve the physical and reference count relation through the running clocks.

(defthmd s260-reference-counts-appear-on-the-physical-preclock-pins
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (s260-physical-counts-match-reference prior fixed s)
             (and (equal (s260-pin "length" pre) (len (acl2::tp-get :tape s)))
                  (equal (s260-pin "cached" pre) (nfix (acl2::tp-get :cached s))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-carry-table (pins (list 1 rx)))
                 (:instance s260-length-and-cached-snapshot
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-physical-counts-match-reference cons-equal
                                       car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-running-step-advances-the-physical-and-reference-counts-together
  (b* ((p (list 1 rx)) ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-running-core-contacts-p p prior fixed edge rom s)
                  (not (s260-reference-cancel-p s)) (s260-matched-serial-state prior fixed s g)
                  (s260-physical-counts-match-reference prior fixed s) (s260-reference-counts-fit-to-run s))
             (and (s260-physical-counts-match-reference next fixed ref)
                  (implies (not commit) (s260-reference-counts-fit-to-run ref)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-running-parser-and-uart-follow-the-service-through-the-completion-reply
                 s260-done-updates-the-released-service-counts s260-reference-counts-appear-on-the-physical-preclock-pins
                 s260-reference-running-counts-advance-only-on-commit s260-aligned-engine-has-a-plan
                 (:instance s260-reached-length-is-eight-bits (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-running-core-contacts-p
                                       s260-physical-counts-match-reference s260-reference-counts-fit-to-run
                                       s260-core-matches-running-model s260-reference-cancel-means-the-parser-issued-clear
                                       car-cons cdr-cons natp nfix (:type-prescription len)
                                       (:e bitp) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-running-counts-agree-on-any-binary-running-pin
  (b* (((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-running-core-contacts-p p prior fixed edge rom s)
                  (not (s260-reference-cancel-p s)) (s260-matched-serial-state prior fixed s g)
                  (s260-physical-counts-match-reference prior fixed s) (s260-reference-counts-fit-to-run s))
             (and (s260-physical-counts-match-reference next fixed ref)
                  (implies (not commit) (s260-reference-counts-fit-to-run ref)))))
  :hints (("Goal" :use (s260-binary-pin-is-a-pair
                 (:instance s260-running-step-advances-the-physical-and-reference-counts-together (rx (cadr p))))
           :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-reference-and-physical-counts-match-through-running-history
  (b* ((after (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
                  (s260-running-core-history-p pins prior fixed edge rom s)
                  (s260-matched-serial-state prior fixed s g)
                  (s260-physical-counts-match-reference prior fixed s) (s260-reference-counts-fit-to-run s))
             (s260-physical-counts-match-reference after fixed model)))
  :hints (("Goal" :induct (s260-compute-serial-induction pins prior fixed edge rom s g owner)
           :in-theory (union-theories '(s260-compute-serial-induction endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-running-counts-agree-on-any-binary-running-pin (p (car pins)))
                 (:instance s260-running-record-on-one-edge (p (car pins)))
                 (:instance s260-first-run-done-at-pair (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s)
                    (s260-running-core-history-p pins prior fixed edge rom s)
                    (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
                    (:free (before) (s260-state-after-pins (cdr pins) before fixed))
                    (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(s260-same-service-state endp atom car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-state-after-pins pins prior fixed)
                                   (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

(defthmd s260-the-first-step-counts-match-without-assumed-computation
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-uninterrupted-running-input-p segment launched fixed origin rom running))
             (s260-physical-counts-match-reference after fixed ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-first-accepted-step-starts-with-the-reference-counts s260-first-run-origin-is-a-ready-slot-entry
                 s260-first-step-running-uart-contacts-agree-throughout s260-first-run-matches-without-assumed-retirements
                 (:instance s260-reference-and-physical-counts-match-through-running-history
                   (pins segment) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running) (g nil)))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p)
                                      (theory 'minimal-theory)))))

; Expose the exact table relation for every uninterrupted first-STEP prefix.

(defthm stories260k-rtl-length-and-cache-counts-match-the-reference-through-uninterrupted-first-step-completion
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (next (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-released-before-clear-p segment launched fixed)
                  (s260-model-without-cancel segment origin rom running)
                  (s260-reference-run-active-before-each-pin-p segment origin rom running))
             (equal (s260-saved-table next fixed)
                    (list (len (acl2::tp-get :tape ref)) (nfix (acl2::tp-get :cached ref))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-first-step-counts-match-without-assumed-computation
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-uninterrupted-running-input-p
                                       s260-physical-counts-match-reference)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; The observed physical write port selects the old length and the winner at DONE.

(defconst *s260-commit-store-bindings* '(("busy" . 1) ("done" . 1)))
(defconst *s260-commit-store-eqs* '(1 (concat 3 0 (concat 8 "length" 0)) (concat 9 "winner" 0)))

(defthmd s260-checked-tape-write-ports-include-the-source-completion-path
  (and (s260-projected-circuit-okp *s260-tape-command-pins* *s260-rtl-tape-write-inputs*
                                   *s260-rtl-tape-write-inputs* (take 3 *s260-rtl-tape-write-eqs*)
                                   (s260-instrumented-ports) '(("clk" . 0)))
       (equal (s260-specialize-expressions (take 3 *s260-rtl-tape-write-eqs*) *s260-commit-store-bindings*)
              *s260-commit-store-eqs*))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-instrumented-ports)
                                             (:e s260-specialize-expressions) (:e take) (:e equal))
                                            (theory 'minimal-theory)))))

(defthmd s260-commit-store-projection-takes-the-observed-winner-and-length
  (b* ((env (s260-sampled-tape-write-env pre)))
    (implies (and (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) 1))
             (and (s260-binding-agrees-p *s260-commit-store-bindings* env)
                  (equal (svex-env-lookup "length" env) (s260-pin "length" pre))
                  (equal (svex-env-lookup "winner" env) (s260-pin "winner" pre)))))
  :hints (("Goal" :in-theory (enable s260-sampled-tape-write-env s260-tape-inputs s260-port-values
                                    s260-binding-agrees-p s260-pin svex-env-lookup))))

(fgl::def-fgl-thm s260-commit-tape-port-words-for-eight-bit-length-and-nine-bit-winner
  (implies (and (unsigned-byte-p 8 length) (unsigned-byte-p 9 winner))
           (equal (svexlist-eval *s260-commit-store-eqs* (list (cons "length" length) (cons "winner" winner)))
                  (list 1 (* 8 length) winner)))
  :rule-classes nil)

(defthmd s260-commit-store-expressions-denote-the-physical-write
  (b* ((env (s260-sampled-tape-write-env pre)) (length (s260-pin "length" pre)) (winner (s260-pin "winner" pre)))
    (implies (and (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) 1)
                  (unsigned-byte-p 8 length) (unsigned-byte-p 9 winner))
             (equal (svexlist-eval (take 3 *s260-rtl-tape-write-eqs*) env)
                    (list 1 (* 8 length) winner))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-checked-tape-write-ports-include-the-source-completion-path
                 s260-commit-store-projection-takes-the-observed-winner-and-length
                 (:instance s260-specialized-expressions-denote
                   (bindings *s260-commit-store-bindings*) (xs (take 3 *s260-rtl-tape-write-eqs*)) (env (s260-sampled-tape-write-env pre)))
                 (:instance s260-commit-tape-port-words-for-eight-bit-length-and-nine-bit-winner
                   (length (s260-pin "length" pre)) (winner (s260-pin "winner" pre))))
           :in-theory (e/d (svexlist-eval svex-eval svex-apply svex-env-lookup)
                           (s260-sampled-tape-write-env 4vec-concat)))))

(defthmd s260-the-physical-tape-port-stores-the-winner-at-length-on-done
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (length (s260-pin "length" pre)) (winner (s260-pin "winner" pre)))
    (implies (and (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) 1)
                  (unsigned-byte-p 8 length) (unsigned-byte-p 9 winner))
             (equal (s260-port-values *s260-tape-command-pins* pre)
                    (list 1 (* 8 length) winner))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-checked-tape-write-ports-include-the-source-completion-path
                 (:instance s260-instrumented-combinational-ports
                   (outputs *s260-tape-command-pins*) (inputs *s260-rtl-tape-write-inputs*)
                   (locals *s260-rtl-tape-write-inputs*) (exprs (take 3 *s260-rtl-tape-write-eqs*)))
                 (:instance s260-commit-store-expressions-denote-the-physical-write
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
           :in-theory (union-theories '(s260-sampled-tape-write-env (:e s260-tape-inputs))
                                      (theory 'minimal-theory)))))

(defthmd s260-physical-completion-tape-word-and-observed-row-match-the-winner
  (b* ((fixed (s260-source-configuration))
       ((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed))
       (length (s260-pin "length" pre)) (winner (s260-pin "winner" pre)))
    (implies (and (bitp rx) (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) 1)
                  (unsigned-byte-p 8 length) (unsigned-byte-p 9 winner) (unsigned-byte-p 11 probe))
             (and (equal (s260-tape-row t pre post) (list (list :tape (list :tape length) winner)))
                  (equal (s260-physical-tape-word probe (s260-saved-tape next fixed))
                         (if (equal probe length) winner
                           (s260-physical-tape-word probe (s260-saved-tape prior fixed)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-physical-tape-port-stores-the-winner-at-length-on-done
                   (pins (list 1 rx)) (fixed (s260-source-configuration)))
                 (:instance s260-tape-row-from-command-pins
                   (app 1)
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (length (s260-pin "length" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))))
                   (tok (s260-pin "winner" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))))
                 (:instance s260-parked-tape-fields
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))))
                 (:instance s260-tape-di-data-field (pins (list 1 rx)) (fixed (s260-source-configuration)))
                 (:instance s260-tape-state-carried-between-rises (pins (list 1 rx)) (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read (pins (list 1 rx))))
           :in-theory (union-theories '(s260-bit-pins-are-four-state
                                       (:e bitp) (:e 4vec-p) (:e equal) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Refine the new tape contents and the observed write at the commit edge.

(defthmd s260-running-core-contacts-split-off-a-prefix
  (implies (and (natp edge) (s260-running-core-history-p (append a b) prior fixed edge rom s))
           (s260-running-core-history-p b (s260-state-after-pins a prior fixed) fixed
                                        (+ edge (len a)) rom (s260-reference-after-pins a edge rom s)))
  :hints (("Goal" :induct (s260-compute-model-induct a prior fixed edge rom s)
           :in-theory (e/d (s260-compute-model-induct s260-state-after-pins s260-reference-after-pins
                             s260-running-core-history-p s260-same-service-state len nfix natp endp atom binary-append)
                            (acl2::tp-cycle s260-service-rise s260-instrumented-rise s260-running-core-contacts-p)))))

(defthmd s260-read-the-last-running-contacts-after-a-matching-prefix
  (implies (and (natp edge) (s260-running-core-history-p (append segment (list p)) prior fixed edge rom s))
           (s260-running-core-contacts-p p (s260-state-after-pins segment prior fixed) fixed
                                         (+ edge (len segment)) rom (s260-reference-after-pins segment edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-running-core-contacts-split-off-a-prefix (a segment) (b (list p))))
           :expand ((:free (q e model) (s260-running-core-history-p (list p) q fixed e rom model)))
           :in-theory (union-theories '(endp atom car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-on-reference-commit-the-source-writes-the-token-at-the-end-of-its-tape
  (b* ((fixed (s260-source-configuration)) (p (list 1 rx))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom s))
       (tape (acl2::tp-get :tape s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-running-core-contacts-p p prior fixed edge rom s)
                  (not (s260-reference-cancel-p s)) (s260-physical-counts-match-reference prior fixed s)
                  (unsigned-byte-p 11 probe) (s260-known-tape-word-p probe prior s) commit)
             (and (s260-known-tape-word-p probe next ref)
                  (equal (s260-tape-row t pre post) (list (list :tape (list :tape (len tape)) (cadr commit)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-reference-counts-appear-on-the-physical-preclock-pins (fixed (s260-source-configuration)))
                 (:instance s260-aligned-engine-has-a-plan (fixed (s260-source-configuration)))
                 s260-reference-running-counts-advance-only-on-commit s260-physical-completion-tape-word-and-observed-row-match-the-winner
                 (:instance s260-appending-one-word-increases-the-tape-length
                   (tape (acl2::tp-get :tape s)) (word (cadr (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s)))))
                 (:instance s260-nth-tape-with-appended-token
                   (i probe) (tape (acl2::tp-get :tape s)) (tok (cadr (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s))))))
           :in-theory (union-theories '(s260-running-core-contacts-p s260-known-tape-word-p unsigned-byte-p
                                       integer-range-p natp nfix (:e expt) (:e equal) (:e bitp) (:e <)
                                       (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Connect that commit edge to the tape established by the run from reset.

(defthmd s260-an-uninterrupted-nonterminal-first-step-keeps-known-tape-words
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (consp (acl2::tp-get :plan model)) (unsigned-byte-p 11 probe))
             (s260-known-tape-word-p probe ending model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-every-occupied-tape-word-matches-the-model-through-the-nonterminal-first-step)
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                                       s260-known-tape-word-p nfix natp unsigned-byte-p integer-range-p
                                       (:e binary-+) acl2::associativity-of-+ acl2::fold-consts-in-+ (:e expt) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-uninterrupted-first-step-commit-matches-the-tape-and-its-observed-write
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (whole (append segment (list p))) (edge (+ origin (len segment)))
       ((mv next pre post) (s260-instrumented-rise ending p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running)
                  (unsigned-byte-p 11 probe) commit)
             (and (s260-known-tape-word-p probe next ref)
                  (equal (s260-tape-row t pre post)
                         (list (list :tape (list :tape (len (acl2::tp-get :tape model))) (cadr commit)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-first-run-matches-without-assumed-retirements
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-uninterrupted-running-input-splits
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-strict-prefix-ends-in-an-aligned-state
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 s260-an-uninterrupted-nonterminal-first-step-keeps-known-tape-words
                 s260-the-first-step-counts-match-without-assumed-computation
                 (:instance s260-first-step-running-uart-contacts-agree-throughout
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-read-the-last-running-contacts-after-a-matching-prefix
                   (p (list 1 finish-rx)) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-single-matching-compute-pin-has-permission-and-no-reference-cancel
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))))
                 (:instance s260-on-reference-commit-the-source-writes-the-token-at-the-end-of-its-tape
                   (rx finish-rx) (rom (s260-trained-tensors))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment)))))
           :in-theory (union-theories '(s260-ready-slot-entry car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-uninterrupted-first-step-commit-appends-the-reference-token-and-preserves-the-tape
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       ((mv next pre post) (s260-instrumented-rise ending p fixed))
       ((mv ref & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx)
                  (acl2::tp-pins-p pins) (s260-released-before-clear-p pins launched fixed)
                  (s260-model-without-cancel pins origin rom running)
                  (s260-reference-run-active-before-each-pin-p pins origin rom running)
                  (unsigned-byte-p 11 probe) commit)
             (and (implies (< probe (len (acl2::tp-get :tape ref)))
                           (equal (s260-physical-tape-word probe (s260-saved-tape next fixed))
                                  (nth probe (acl2::tp-get :tape ref))))
                  (equal (s260-tape-row t pre post)
                         (list (list :tape (list :tape (len (acl2::tp-get :tape model))) (cadr commit)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-uninterrupted-first-step-commit-matches-the-tape-and-its-observed-write
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-uninterrupted-running-input-p
                                       s260-known-tape-word-p unsigned-byte-p integer-range-p natp nfix (:e expt))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
