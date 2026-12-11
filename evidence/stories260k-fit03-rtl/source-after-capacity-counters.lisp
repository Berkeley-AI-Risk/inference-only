(in-package "SV")
(include-book "source-terminal-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-compiled-counter-cut-at-129-holds-unless-reset-or-clear
  (implies (and (bitp rst) (bitp valid) (bitp sending) (unsigned-byte-p 5 index)
                (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                (unsigned-byte-p 8 crc) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                (bitp core-busy) (bitp sampler-busy)
                (unsigned-byte-p 128 seed-upper) (unsigned-byte-p 128 seed-lower)
                (unsigned-byte-p 9 winner-upper) (unsigned-byte-p 9 winner-lower))
    (let* ((winner (4vec winner-upper winner-lower))
           (pending (4vec seed-upper seed-lower))
           (commands (s03-packet-observed-control-values
                       (list rst valid sending index opcode lo hi crc rx wait 129 core-busy sampler-busy 0 winner)))
           (next (s03-parser-register-next rst valid sending index opcode lo hi crc rx wait 129
                                           core-busy sampler-busy 0 winner pending 128)))
      (equal (nthcdr 7 next)
             (if (or (equal rst 0) (equal (nth 1 commands) 1)) '(0 0) '(129 128)))))
  :rule-classes nil))

(local (defthmd s03-the-parser-clear-vector-field-is-the-measured-clear-wire
  (equal (nth 1 (s03-measured-paths *s03-packet-output-paths* pre))
         (svex-env-lookup "clear" pre))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths nth) (svex-env-lookup))))))

(defthm stories260k-fit03-after-the-capacity-commit-the-129-token-length-and-128-token-cache-hold-or-clear-together
  (b* (((mv & pre post) (s03-source-edge env))
       (winner (4vec winner-upper winner-lower))
       (pending (4vec seed-upper seed-lower))
       (packet (list rst valid sending index opcode lo hi crc rx wait 129 core-busy sampler-busy 0 winner)))
    (implies (and (bitp rst) (bitp valid) (bitp sending) (unsigned-byte-p 5 index)
                  (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                  (unsigned-byte-p 8 crc) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                  (bitp core-busy) (bitp sampler-busy)
                  (unsigned-byte-p 128 seed-upper) (unsigned-byte-p 128 seed-lower)
                  (unsigned-byte-p 9 winner-upper) (unsigned-byte-p 9 winner-lower)
                  (equal (s03-measured-paths *s03-parser-input-and-state-paths* pre)
                         (append packet (list pending 128)))
                  (equal (s03-measured-paths *s03-packet-inputs* pre) packet))
      (equal (nthcdr 7 (s03-measured-paths *s03-parser-output-state-paths* post))
             (if (or (equal rst 0) (equal (svex-env-lookup "clear" pre) 1)) '(0 0) '(129 128)))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-registers-step-from-the-observed-source-inputs
                 stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
                 s03-the-compiled-counter-cut-at-129-holds-unless-reset-or-clear
                 (:instance s03-the-parser-clear-vector-field-is-the-measured-clear-wire
                            (pre (mv-nth 1 (s03-source-edge env))))
                 (:instance s03-observed-parser-update-uses-the-extracted-register-equations
                            (length 129) (done 0) (cached 128)
                            (winner (4vec winner-upper winner-lower)) (pending (4vec seed-upper seed-lower))))
           :in-theory (union-theories '((:e binary-append) binary-append cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
