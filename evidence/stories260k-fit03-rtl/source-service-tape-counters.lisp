(in-package "SV")
(include-book "source-parser-contact-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s03-tape-counter-state-paths* '("length" "cached"))
(defconst *s03-source-tape-counter-equations*
  (list (nth 7 *s03-parser-register-equations*) (nth 8 *s03-parser-register-equations*)))

(defund s03-reference-tape-counter-clock (rst clear done appendp length cached)
  (cond ((or (equal rst 0) (equal clear 1)) '(0 0))
        ((equal done 1) (list (1+ length) length))
        ((equal appendp 1) (list (1+ length) cached))
        (t (list length cached))))

(defund s03-observed-tape-counter-clock (inputs)
  (svexlist-eval *s03-source-tape-counter-equations*
                (pairlis$ *s03-parser-input-and-state-paths* inputs)))

(local (defthmd s03-the-two-tape-counter-results-are-the-last-two-fields-of-the-physical-parser-step
  (let* ((edge (s03-source-edge env))
         (inputs (s03-measured-paths *s03-parser-input-and-state-paths* (mv-nth 1 edge))))
    (equal (s03-measured-paths *s03-tape-counter-state-paths* (mv-nth 2 edge))
           (s03-observed-tape-counter-clock inputs)))
  :hints (("Goal"
           :use (stories260k-fit03-parser-registers-step-from-the-observed-source-inputs)
           :in-theory (enable s03-observed-tape-counter-clock s03-update-observed-parser-state
                              s03-measured-paths svexlist-eval nth)))))

(local (defthmd s03-the-pending-register-does-not-feed-either-tape-counter
  (let ((packet (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner)))
    (equal (s03-observed-tape-counter-clock (append packet (list pending cached)))
           (s03-observed-tape-counter-clock (append packet (list 0 cached)))))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-source-tape-counter-equations*)
                            (env1 (pairlis$ *s03-parser-input-and-state-paths*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner pending cached)))
                            (env2 (pairlis$ *s03-parser-input-and-state-paths*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner 0 cached)))))
           :in-theory (e/d (s03-observed-tape-counter-clock svex-envs-agree svex-env-lookup-of-cons-split
                            svexlist-vars pairlis$)
                           (svexlist-eval svex-env-lookup))))))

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
    (implies (and (natp length) (<= length 128))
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
                  (bitp core-busy) (bitp sampler-busy) (bitp done) (unsigned-byte-p 9 winner)
                  (unsigned-byte-p 8 length) (<= length 128) (unsigned-byte-p 8 cached))
      (equal (s03-observed-tape-counter-clock (append packet (list pending cached)))
             (s03-reference-tape-counter-clock rst (nth 1 command) done (nth 2 command) length cached))))
  :hints (("Goal"
           :use (s03-the-pending-register-does-not-feed-either-tape-counter
                 (:instance s03-the-counter-cut-projects-the-last-two-parser-step-results (pending 0))
                 (:instance s03-the-parser-spec-counters-have-the-reference-priorities-at-legal-tape-lengths (pending 0))
                 (:instance stories260k-fit03-source-packet-cut-registers (pending-seed 0))
                 stories260k-fit03-source-packet-cut-controls)
           :in-theory (union-theories '(s03-packet-observed-control-values s03-packet-interface
                                        (:e unsigned-byte-p) unsigned-byte-p integer-range-p natp
                                        (:e pairlis$) binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-measured-tape-extent-and-cache-counters-follow-the-reset-clear-commit-and-append-priorities
  (b* (((mv & pre post) (s03-source-edge env))
       (packet (list rst valid sending index opcode lo hi crc rx wait length
                     core-busy sampler-busy done winner))
       (command (s03-measured-paths *s03-packet-output-paths* pre)))
    (implies (and (bitp rst) (bitp valid) (bitp sending)
                  (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                  (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                  (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                  (bitp core-busy) (bitp sampler-busy) (bitp done) (unsigned-byte-p 9 winner)
                  (unsigned-byte-p 8 length) (<= length 128) (unsigned-byte-p 8 cached)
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
