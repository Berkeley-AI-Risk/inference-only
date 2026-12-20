(in-package "SV")

(include-book "shell-current-epoch-embedding" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-step-retention" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-tied-header-handoff" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-embedding-post-clear-start-window (clear drain-stalls wait embedding-stalls envs outs)
  (let* ((last (+ 2 clear (* 2 drain-stalls)))
         (epoch (+ 2 last))
         (step (+ epoch (* 2 wait)))
         (read (+ 2 step))
         (ready-wait (+ 2 read))
         (start (fq468-after-clocks embedding-stalls ready-wait)))
    (and (natp clear) (natp drain-stalls) (natp wait)
         (fq468-shell-qualified-clear-pulse clear envs outs)
         (fq468-shell-clear-drain-history drain-stalls (+ 2 clear) envs outs)
         (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1)
         (fq468-shell-live-tape-window (+ 1 wait) epoch envs outs)
         (fq468-shell-prefix-replay-step-clock step envs outs)
         (fq468-clock (fq468-first-tape-edge-fsm-constraints) read envs outs)
         (fq468-live-shell-clock read envs outs)
         (fq468-embedding-stall-window embedding-stalls ready-wait envs outs)
         (fq468-live-shell-clock start envs outs)
         (fq468-live-embedding-start start envs outs))))

(local (defthm fq468-current-epoch-metadata-and-start-observe-the-retained-embedding-token
  (and (equal (fq468-tied-header-guard-pin 'token-seen k outs)
              (fq468-embedding-retention-pin 'token-seen k outs))
       (equal (fq468-embedding-pin 'retained-token k outs)
              (fq468-embedding-retention-pin 'token-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-tied-header-guard-pin fq468-embedding-retention-pin fq468-embedding-pin
                            (:e fq468-tied-header-guard-fsm-output-map)
                            (:e fq468-embedding-retention-fsm-output-map)
                            (:e fq468-embedding-token-edge-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-later-step-metadata-belongs-to-the-token-written-in-its-tape-epoch
  (let* ((outs (fq468-outputs envs initst))
         (epoch (+ 2 (+ 2 clear (* 2 drain-stalls))))
         (step (+ epoch (* 2 wait)))
         (start (fq468-after-clocks embedding-stalls (+ 2 (+ 2 step))))
         (active (+ 2 start))
         (header (fq468-after-clocks retain active))
         (slot (fq468-shell-prefix-pin 'committed-seen step outs))
         (token (fq468-shell-visible-tape-model-word (+ 1 wait) slot epoch envs outs nil)))
    (implies (and (fq468-embedding-post-clear-start-window clear drain-stalls wait embedding-stalls envs outs)
                  (fq468-embedding-retained-token-window retain active envs outs)
                  (fq468-first-step-owned-header-window
                   selected header reads later request request-clocks dispatch-clocks metadata-stalls
                   fifo-clocks owner-clocks envs outs))
             (and (equal selected token)
                  (unsigned-byte-p 12 token) (< token 4019)
                  (equal (fq468-tied-header-consumer-pin 'next-exponent (+ 2 header) outs)
                         (car (fq468-tied-header-model-fields token)))
                  (equal (fq468-tied-header-consumer-pin 'next-multiplier (+ 2 header) outs)
                         (cdr (fq468-tied-header-model-fields token))))))
  :hints (("Goal"
           :use (fq468-g50-clear-and-later-step-start-embedding-with-the-new-epoch-token
                 (:instance fq468-g50-embedding-token-follows-the-accepted-start-through-the-live-prefix
                    (n retain)
                    (k (+ 2 (fq468-after-clocks embedding-stalls
                               (+ 2 (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))))))))
                 (:instance fq468-current-epoch-metadata-and-start-observe-the-retained-embedding-token
                    (k (+ 2 (fq468-after-clocks embedding-stalls
                               (+ 2 (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait)))))))
                    (outs (fq468-outputs envs initst)))
                 (:instance fq468-current-epoch-metadata-and-start-observe-the-retained-embedding-token
                    (k (fq468-after-clocks retain
                        (+ 2 (fq468-after-clocks embedding-stalls
                               (+ 2 (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))))))))
                    (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-owned-metadata-request-installs-the-first-step-header
                    (token selected)
                    (header (fq468-after-clocks retain
                        (+ 2 (fq468-after-clocks embedding-stalls
                               (+ 2 (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))))))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq468-embedding-post-clear-start-window fq468-tied-header-consumer-clock))
           :do-not-induct t))
  :rule-classes nil)
