(in-package "SV")
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-seed-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-measured-acceptable-settings-p (pre crc wait high winner)
  (and (unsigned-byte-p 8 crc) (unsigned-byte-p 14 wait)
       (unsigned-byte-p 8 high) (unsigned-byte-p 9 winner)
       (equal (s03-measured-paths *s03-packet-inputs* pre)
              (list 1 1 0 19 3 2 high crc crc wait 0 0 0 0 winner))))

(local (fgl::def-fgl-thm s03-the-valid-settings-crc-requests-seed-write-and-a-version-two-reply
  (implies (and (unsigned-byte-p 8 crc) (unsigned-byte-p 14 wait)
                (unsigned-byte-p 8 high) (unsigned-byte-p 9 winner))
    (equal (s03-packet-observed-control-values (list 1 1 0 19 3 2 high crc crc wait 0 0 0 0 winner))
           '(0 0 0 0 1 1 2 #x83)))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-valid-idle-settings-crc-enables-seed-write-and-the-version-two-reply
  (let ((pre (mv-nth 1 (s03-source-edge env))))
    (implies (s03-measured-acceptable-settings-p pre crc wait high winner)
      (equal (s03-measured-paths *s03-packet-output-paths* pre)
             '(0 0 0 0 1 1 2 #x83))))
  :hints (("Goal"
           :use (stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
                 s03-the-valid-settings-crc-requests-seed-write-and-a-version-two-reply)
           :in-theory (union-theories '(s03-measured-acceptable-settings-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-the-seed-clock-receives-the-clear-and-write-controls-from-the-settings-decoder
  (implies (and (s03-measured-acceptable-settings-p pre crc wait high winner)
                (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 0 0 1 1 2 #x83)))
    (equal (s03-seed-command-at-clock pre)
           (list 1 0 1 (svex-env-lookup "pending_seed" pre)
                 (svex-env-lookup (make-svar :name '("sampler" . "phase")) pre)
                 (svex-env-lookup (make-svar :name '("sampler" . "row")) pre))))
  :hints (("Goal" :in-theory (e/d (s03-measured-acceptable-settings-p s03-measured-paths
                                    s03-seed-command-at-clock s14-old-pin)
                                 (svex-env-lookup svex-env-fix))))))

(defthm stories260k-fit03-an-accepted-physical-settings-crc-initializes-both-saved-generator-pairs
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv after pre &) (s03-source-edge env))
       (seed (svex-env-lookup "pending_seed" pre))
       (phase (svex-env-lookup (make-svar :name '("sampler" . "phase")) pre))
       (row (svex-env-lookup (make-svar :name '("sampler" . "row")) pre))
       (initialized (acl2::ts-initial seed)))
    (implies (and (s03-measured-acceptable-settings-p pre crc wait high winner)
                  (unsigned-byte-p 128 seed) (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row)
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior)))
      (equal (s03-saved-seed-and-generator after) (append initialized initialized))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-measured-valid-idle-settings-crc-enables-seed-write-and-the-version-two-reply
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-seed-clock-receives-the-clear-and-write-controls-from-the-settings-decoder
                            (pre (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common)))))
                 stories260k-fit03-defined-generator-commands-advance-the-actual-saved-words-by-the-reference-rule)
           :in-theory (e/d (s03-measured-seed-command-defined-p s03-seed-command-model-step
                            s03-reference-seed-clock 4vec->upper 4vec->lower)
                           (s03-measured-acceptable-settings-p s03-source-edge s03-source-edge-environment
                            s03-seed-word-tuple-defined-p s03-saved-seed-and-generator
                            s03-seed-command-at-clock acl2::ts-initial unsigned-byte-p))))
  :rule-classes nil)
