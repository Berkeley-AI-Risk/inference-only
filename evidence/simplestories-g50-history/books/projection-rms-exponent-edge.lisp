(in-package "SV")

(include-book "embedding-layer-zero-rms-result-exponent-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-job-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-ingress-exponent-latch
  fq468-rms-result-exponent-latch fq468-rms-result-exponent-latch-spec
  fq468-g50-rms-clock-with-no-result-preserves-the-exponent fq468-rms-no-result-exponent-algebra
  (stored) ((phase 1) (valid 0)) t stored)
 (fq468-terminal-head-job-theorem
  fq468-g50-qkv-start-latches-the-offered-exponent-and-descriptor fq468-qkv-start-descriptor-algebra
  (offered-exp offered-layer offered-job)
  ((phase 0) (start 1) (valid 0) (locked 1) (clear 0) (upstream 0) (fail 0)
   (stream-fail 0) (engine-fail 0) (weight-error 0) (result-error 0) (group-error 0)
   (stream-done 0) (engine-done 0))
  (start-ready start-transfer next-phase next-fail next-exponent next-layer next-job
               next-rows next-columns next-groups next-row)
  (and (equal start-ready 1) (equal start-transfer 1) (equal next-phase 1) (equal next-fail 0)
       (equal next-exponent offered-exp) (equal next-layer offered-layer)
       (equal next-job offered-job) (equal next-columns 256) (equal next-row 0)
       (equal next-rows (if (equal offered-job 0) 256 128))
       (equal next-groups (if (equal offered-job 0) 4 2)))
  (and (< offered-layer 6) (< offered-job 3))))
