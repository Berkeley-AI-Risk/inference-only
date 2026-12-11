(in-package "SV")
(include-book "source-parser-physical-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-six-compiled-parser-equations-do-not-read-the-sample-winner
  (equal (s03-parser-prefix-clock
           (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner pending cached))
         (s03-parser-prefix-clock
           (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done 0 pending cached)))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-physical-parser-prefix-equations*)
                            (env1 (pairlis$ *s03-parser-input-and-state-paths*
                                     (list rst valid sending index opcode lo hi crc rx wait length
                                           core-busy sampler-busy done winner pending cached)))
                            (env2 (pairlis$ *s03-parser-input-and-state-paths*
                                     (list rst valid sending index opcode lo hi crc rx wait length
                                           core-busy sampler-busy done 0 pending cached)))))
           :in-theory (e/d (s03-parser-prefix-clock svex-envs-agree svex-env-lookup-of-cons-split
                            svexlist-vars pairlis$)
                           (svexlist-eval svex-env-lookup))))))

(local (defthmd s03-an-inactive-receiver-byte-does-not-feed-the-six-parser-results
  (equal (take 6 (s03-parser-register-spec 1 0 0 index opcode lo hi crc rx wait length
                                           core-busy sampler-busy 0 0 0 0))
         (take 6 (s03-parser-register-spec 1 0 0 index opcode lo hi crc nil wait length
                                           core-busy sampler-busy 0 0 0 0)))
  :hints (("Goal"
           :in-theory (enable s03-parser-register-spec s03-packet-controls acl2::take)))))

(local (defthmd s03-six-parser-results-from-a-truncation-retain-the-reference-projections
  (implies (and (equal prefix (take 6 next))
                (s03-parser-prefix-matches-registers-p partial
                  (nth 0 next) (nth 1 next) (nth 2 next) (nth 3 next) (nth 4 next))
                (implies (equal (cadr partial) 3) (equal (nth 5 next) wait)))
    (and (s03-parser-prefix-matches-registers-p partial
           (nth 0 prefix) (nth 1 prefix) (nth 2 prefix) (nth 3 prefix) (nth 4 prefix))
         (implies (equal (cadr partial) 3) (equal (nth 5 prefix) wait))))
  :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-take (:e nfix) (:e <))
                                            (theory 'minimal-theory))))))

(defund s03-measured-parser-reference-clock-p (pre partial valid rx wait length core-busy sampler-busy)
  (b* (((list index opcode lo hi crc &) (s03-measured-paths *s03-physical-parser-prefix-fields* pre)))
    (and (bitp valid) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait) (<= wait 9359)
         (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
         (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
         (unsigned-byte-p 8 length) (bitp core-busy) (bitp sampler-busy)
         (s03-parser-prefix-matches-registers-p partial index opcode lo hi crc)
         (equal (s03-measured-paths *s03-packet-inputs* pre)
                (list 1 valid 0 index opcode lo hi crc rx wait length core-busy sampler-busy 0 (svex-env-lookup "winner" pre))))))

(defthm stories260k-fit03-a-released-physical-parser-edge-preserves-the-reference-packet-prefix-and-settings-deadline
  (b* (((mv & pre post) (s03-source-edge env))
       (output (s03-measured-paths *s03-physical-parser-prefix-fields* post))
       ((mv & partial-next wait-next) (acl2::ts-parse (if (equal valid 1) rx nil) partial wait)))
    (implies (s03-measured-parser-reference-clock-p pre partial valid rx wait length core-busy sampler-busy)
      (and (s03-parser-prefix-matches-registers-p partial-next
              (nth 0 output) (nth 1 output) (nth 2 output) (nth 3 output) (nth 4 output))
           (implies (equal (cadr partial-next) 3) (equal (nth 5 output) wait-next)))))
  :hints (("Goal"
           :use ((:instance s03-the-actual-source-edge-clocks-the-six-parser-fields-using-the-checked-prefix-equations)
                 (:instance s03-the-six-compiled-parser-equations-do-not-read-the-sample-winner
                            (rst 1) (sending 0) (done 0)
                            (winner (svex-env-lookup "winner" (mv-nth 1 (s03-source-edge env))))
                            (index (nth 0 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (opcode (nth 1 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (lo (nth 2 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (hi (nth 3 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (crc (nth 4 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (pending (svex-env-lookup "pending_seed" (mv-nth 1 (s03-source-edge env))))
                            (cached (svex-env-lookup "cached" (mv-nth 1 (s03-source-edge env)))))
                 (:instance s03-the-six-physical-parser-fields-follow-the-parser-spec-even-when-the-pending-seed-is-unknown
                            (rst 1) (sending 0) (done 0) (winner 0)
                            (index (nth 0 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (opcode (nth 1 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (lo (nth 2 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (hi (nth 3 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (crc (nth 4 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (pending (svex-env-lookup "pending_seed" (mv-nth 1 (s03-source-edge env))))
                            (cached (svex-env-lookup "cached" (mv-nth 1 (s03-source-edge env)))))
                 (:instance stories260k-fit03-parser-cut-maintains-the-reference-partial-packet-and-crc
                            (age wait) (pending-seed 0) (cached 0) (byte (if (equal valid 1) rx nil))
                            (index (nth 0 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (opcode (nth 1 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (lo (nth 2 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (hi (nth 3 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (crc (nth 4 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env))))))
                 (:instance s03-an-inactive-receiver-byte-does-not-feed-the-six-parser-results
                            (index (nth 0 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (opcode (nth 1 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (lo (nth 2 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (hi (nth 3 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env)))))
                            (crc (nth 4 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env))))))
                 (:instance s03-six-parser-results-from-a-truncation-retain-the-reference-projections
                            (prefix (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 2 (s03-source-edge env))))
                            (next (s03-parser-register-spec 1 valid 0
                                    (nth 0 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env))))
                                    (nth 1 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env))))
                                    (nth 2 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env))))
                                    (nth 3 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env))))
                                    (nth 4 (s03-measured-paths *s03-physical-parser-prefix-fields* (mv-nth 1 (s03-source-edge env))))
                                    (if (equal valid 1) rx nil) wait length core-busy sampler-busy 0 0 0 0))
                            (partial (mv-nth 1 (acl2::ts-parse (if (equal valid 1) rx nil) partial wait)))
                            (wait (mv-nth 2 (acl2::ts-parse (if (equal valid 1) rx nil) partial wait)))))
           :cases ((equal valid 1))
           :in-theory (e/d (s03-measured-parser-reference-clock-p s03-measured-paths
                            nth mv-nth bitp unsigned-byte-p integer-range-p natp)
                           (s03-source-edge s03-parser-prefix-clock s03-parser-register-spec
                            s03-parser-prefix-matches-registers-p acl2::ts-parse svex-env-lookup
                            acl2::take acl2::nth-of-take))))
  :rule-classes nil)
