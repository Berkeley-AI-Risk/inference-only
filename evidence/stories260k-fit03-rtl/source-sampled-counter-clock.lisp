(in-package "SV")
(include-book "source-parser-and-counter-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Neither a pending seed nor the sampler winner feeds the tape counters.
; The two command probes that control those counters also ignore the winner.

(local (defconst *s03-tape-counter-command-expressions*
  (list (nth 1 *s03-packet-equations*) (nth 2 *s03-packet-equations*))))

(local (defthmd s03-the-tape-counter-cut-does-not-read-the-four-state-payloads
  (let ((prefix (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done)))
    (equal (s03-observed-tape-counter-clock (append prefix (list winner pending cached)))
           (s03-observed-tape-counter-clock (append prefix (list 0 0 cached)))))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-source-tape-counter-equations*)
                            (env1 (pairlis$ *s03-parser-input-and-state-paths*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner pending cached)))
                            (env2 (pairlis$ *s03-parser-input-and-state-paths*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done 0 0 cached)))))
           :in-theory (e/d (s03-observed-tape-counter-clock svex-envs-agree svex-env-lookup-of-cons-split
                            svexlist-vars pairlis$)
                           (svexlist-eval svex-env-lookup))))))

(local (defthmd s03-clear-and-append-controls-do-not-read-the-four-state-winner
  (let ((prefix (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done)))
    (equal (svexlist-eval *s03-tape-counter-command-expressions* (pairlis$ *s03-packet-inputs* (append prefix (list winner))))
           (svexlist-eval *s03-tape-counter-command-expressions* (pairlis$ *s03-packet-inputs* (append prefix '(0))))))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-tape-counter-command-expressions*)
                            (env1 (pairlis$ *s03-packet-inputs*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner)))
                            (env2 (pairlis$ *s03-packet-inputs*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done 0)))))
           :in-theory (e/d (svex-envs-agree svex-env-lookup-of-cons-split svexlist-vars pairlis$)
                           (svexlist-eval svex-env-lookup))))))

(local (defthmd s03-clear-and-append-are-the-second-and-third-packet-cut-words
  (let* ((env (pairlis$ *s03-packet-inputs* packet))
         (cmd (s03-packet-observed-control-values packet)))
    (equal (svexlist-eval *s03-tape-counter-command-expressions* env)
           (list (nth 1 cmd) (nth 2 cmd))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observed-control-values svexlist-eval-of-cons
                                        svexlist-eval-nil nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-two-tape-counter-results-are-the-last-two-fields-of-the-physical-parser-step
  (let* ((edge (s03-source-edge env))
         (inputs (s03-measured-paths *s03-parser-input-and-state-paths* (mv-nth 1 edge))))
    (equal (s03-measured-paths *s03-tape-counter-state-paths* (mv-nth 2 edge))
           (s03-observed-tape-counter-clock inputs)))
  :hints (("Goal"
           :use (stories260k-fit03-parser-registers-step-from-the-observed-source-inputs)
           :in-theory (enable s03-observed-tape-counter-clock s03-update-observed-parser-state
                              s03-measured-paths svexlist-eval nth)))))

(local (defthmd s03-the-counter-cut-projects-the-last-two-parser-step-results
  (let* ((inputs (list rst valid sending index opcode lo hi crc rx wait length
                       core-busy sampler-busy done winner pending cached))
         (next (s03-parser-register-next rst valid sending index opcode lo hi crc rx wait length
                                          core-busy sampler-busy done winner pending cached)))
    (equal (s03-observed-tape-counter-clock inputs) (list (nth 7 next) (nth 8 next))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-tape-counter-clock s03-parser-register-next
                                        svexlist-eval-of-cons svexlist-eval-nil nth (:e zp) (:e pairlis$)
                                        (:e binary-append) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-parser-spec-counters-have-the-reference-priorities-at-legal-tape-lengths
  (let* ((next (s03-parser-register-spec rst valid sending index opcode lo hi crc rx wait length
                                        core-busy sampler-busy done winner pending cached))
         (controls (s03-packet-controls rst valid sending index opcode lo hi crc rx wait length
                                       core-busy sampler-busy done winner)))
    (implies (and (natp length) (< length 255))
      (equal (list (nth 7 next) (nth 8 next))
             (s03-reference-tape-counter-clock rst (nth 1 controls) done (nth 2 controls) length cached))))
  :hints (("Goal"
           :in-theory (e/d (s03-parser-register-spec s03-reference-tape-counter-clock
                            nth acl2::loghead-identity unsigned-byte-p integer-range-p)
                           (s03-packet-controls acl2::tp-crc))))))

(local (defthmd s03-the-two-tape-counter-svex-equations-follow-the-reference-priorities
  (b* ((packet (list rst valid sending index opcode lo hi crc rx wait length
                    core-busy sampler-busy done winner))
       (command (s03-packet-observed-control-values packet)))
    (implies (and (bitp rst) (bitp valid) (bitp sending)
                  (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                  (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                  (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                  (bitp core-busy) (bitp sampler-busy) (bitp done)
                  (unsigned-byte-p 8 length) (< length 255) (unsigned-byte-p 8 cached))
      (equal (s03-observed-tape-counter-clock (append packet (list pending cached)))
             (s03-reference-tape-counter-clock rst (nth 1 command) done (nth 2 command) length cached))))
  :hints (("Goal"
           :use (s03-the-tape-counter-cut-does-not-read-the-four-state-payloads
                 s03-clear-and-append-controls-do-not-read-the-four-state-winner
                 (:instance s03-clear-and-append-are-the-second-and-third-packet-cut-words
                            (packet (list rst valid sending index opcode lo hi crc rx wait length
                                          core-busy sampler-busy done winner)))
                 (:instance s03-clear-and-append-are-the-second-and-third-packet-cut-words
                            (packet (list rst valid sending index opcode lo hi crc rx wait length
                                          core-busy sampler-busy done 0)))
                 (:instance s03-the-counter-cut-projects-the-last-two-parser-step-results (winner 0) (pending 0))
                 (:instance s03-the-parser-spec-counters-have-the-reference-priorities-at-legal-tape-lengths (winner 0) (pending 0))
                 (:instance stories260k-fit03-source-packet-cut-registers (winner 0) (pending-seed 0))
                 (:instance stories260k-fit03-source-packet-cut-controls (winner 0)))
           :in-theory (union-theories '(s03-packet-observed-control-values s03-packet-interface
                                        (:e unsigned-byte-p) unsigned-byte-p integer-range-p natp
                                        (:e pairlis$) binary-append cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm s03-measured-tape-extent-and-cache-counters-follow-the-control-priorities-with-four-state-payloads
  (b* (((mv & pre post) (s03-source-edge env))
       (packet (list rst valid sending index opcode lo hi crc rx wait length
                     core-busy sampler-busy done winner))
       (command (s03-measured-paths *s03-packet-output-paths* pre)))
    (implies (and (bitp rst) (bitp valid) (bitp sending)
                  (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                  (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                  (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                  (bitp core-busy) (bitp sampler-busy) (bitp done)
                  (unsigned-byte-p 8 length) (< length 255) (unsigned-byte-p 8 cached)
                  (equal (s03-measured-paths *s03-parser-input-and-state-paths* pre)
                         (append packet (list pending cached))))
      (equal (s03-measured-paths *s03-tape-counter-state-paths* post)
             (s03-reference-tape-counter-clock rst (nth 1 command) done (nth 2 command) length cached))))
  :hints (("Goal"
           :use (s03-the-two-tape-counter-results-are-the-last-two-fields-of-the-physical-parser-step
                 s03-the-two-tape-counter-svex-equations-follow-the-reference-priorities
                 stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state)
           :in-theory (e/d (s03-measured-paths) (s03-source-edge s03-observed-tape-counter-clock
                                                s03-reference-tape-counter-clock svex-env-lookup))))
  :rule-classes nil)
