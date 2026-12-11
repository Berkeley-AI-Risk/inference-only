(in-package "SV")
(include-book "source-settings-capture-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-settings-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-reference-seed-is-the-concatenation-of-the-measured-bytes
  (implies (s03-settings-byte-list-p bytes)
    (unsigned-byte-p (* 8 (len bytes)) (acl2::ts-seed-bytes bytes)))
  :hints (("Goal" :induct (acl2::ts-seed-bytes bytes)
           :in-theory (enable s03-settings-byte-list-p acl2::ts-seed-bytes
                              unsigned-byte-p integer-range-p))
          ("Subgoal *1/2"
           :use ((:instance acl2::exponents-add
                            (acl2::r 2) (acl2::i 8) (acl2::j (* 8 (len (cdr bytes))))))))))

(local (defthmd s03-the-accepted-settings-edge-reads-the-pending-seed-before-it-clocks
  (equal (svex-env-lookup "pending_seed" (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common))))
         (s03-pending-settings-word prior))
  :hints (("Goal"
           :use (s03-saving-and-sampling-the-settings-word-uses-the-same-physical-register)
           :in-theory (enable s03-measured-paths)))))

(defthm stories260k-fit03-sixteen-defined-settings-captures-followed-by-an-accepted-crc-install-the-reference-seed
  (b* (((mv bytes defined final) (s03-observed-settings-captures prefix prior common))
       (old (s03-pending-settings-word prior))
       ((mv after pre &) (s03-source-edge (s03-source-edge-environment final pins common)))
       (seed (acl2::ts-seed-bytes bytes))
       (configured (acl2::ts-initial seed)))
    (implies (and defined (s03-settings-byte-list-p bytes) (equal (len bytes) 16)
                  (unsigned-byte-p 128 (4vec->upper old)) (unsigned-byte-p 128 (4vec->lower old))
                  (s03-measured-acceptable-settings-p pre crc wait high winner)
                  (unsigned-byte-p 4 (svex-env-lookup (make-svar :name '("sampler" . "phase")) pre))
                  (unsigned-byte-p 9 (svex-env-lookup (make-svar :name '("sampler" . "row")) pre))
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator final)))
      (equal (s03-saved-seed-and-generator after) (append configured configured))))
  :hints (("Goal"
           :use ((:instance s03-the-reference-seed-is-the-concatenation-of-the-measured-bytes
                            (bytes (mv-nth 0 (s03-observed-settings-captures prefix prior common))))
                 (:instance stories260k-fit03-sixteen-observed-physical-settings-captures-produce-the-reference-request-seed
                            (pins prefix))
                 (:instance s03-the-accepted-settings-edge-reads-the-pending-seed-before-it-clocks
                            (prior (mv-nth 2 (s03-observed-settings-captures prefix prior common))))
                 (:instance stories260k-fit03-an-accepted-physical-settings-crc-initializes-both-saved-generator-pairs
                            (prior (mv-nth 2 (s03-observed-settings-captures prefix prior common)))))
           :in-theory (union-theories '((:e binary-*) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
