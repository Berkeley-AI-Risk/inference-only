(in-package "SV")

(include-book "shell-tape-commit-count-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-cleared-tape-publication-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-shell-healthy-generated-publication-clock (k envs outs)
  (and (fq468-shell-live-tape-clock k envs outs)
       (equal (fq468-shell-tape-count-pin 'owner-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'fail-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'locked-seen k outs) 1)
       (equal (fq468-shell-tape-count-pin 'upstream-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'child-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'lock-fault-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'watchdog-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'public-fault-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'private-fault-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'extra-row-seen k outs) 0)
       (fq468-shell-tape-generated-write-clock (fq468-tape-pin 'count-seen k outs) k envs outs)))

(local
 (defthm fq468-generated-publication-probes-share-the-count-and-admissions
   (and (equal (fq468-shell-tape-count-pin 'count-seen k outs) (fq468-tape-pin 'count-seen k outs))
        (equal (fq468-shell-tape-count-pin 'next-count k outs) (fq468-tape-pin 'count-seen k outs))
        (equal (fq468-shell-tape-count-pin 'generated k outs) (fq468-head-tape-pin 'commit-seen k outs))
        (equal (fq468-tape-pin 'append-seen k outs) (fq468-head-tape-pin 'append-seen k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-shell-tape-count-pin fq468-tape-pin fq468-head-tape-pin
                             (:e fq468-shell-tape-count-ports-fsm-output-map)
                             (:e fq468-first-tape-edge-fsm-output-map) (:e fq468-first-tape-spec)
                             (:e fq468-head-tape-edge-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(defthm fq468-g50-a-healthy-generated-commit-publishes-the-selected-token-at-the-next-slot
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-tape-pin 'count-seen k outs))
         (token (fq468-head-tape-pin 'token-seen k outs)))
    (implies (fq468-shell-healthy-generated-publication-clock k envs outs)
             (and (natp count)
                  (equal (fq468-tape-pin 'count-seen (+ 2 k) outs) (+ 1 count))
                  (equal (fq468-shell-tape-publications 1 k envs outs) (list (cons count token)))
                  (equal (fq468-tape-watched-word count (+ 2 k) outs) token))))
  :hints (("Goal"
           :use ((:instance fq468-g50-generated-tape-count-obeys-the-terminal-row-guard
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-generated-publication-probes-share-the-count-and-admissions
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-generated-publication-probes-share-the-count-and-admissions
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-watched-tape-write-uses-the-accepted-token
                   (slot (fq468-tape-pin 'count-seen k (fq468-outputs envs initst)))))
           :expand ((fq468-shell-tape-publications 1 k envs (fq468-outputs envs initst)))
           :in-theory (e/d (fq468-shell-healthy-generated-publication-clock fq468-shell-live-tape-clock
                            fq468-shell-tape-generated-write-clock fq468-shell-tape-write-token
                            fq468-tape-indexed-append-clock fq468-shell-tape-count-pin fq468-clock fq468-outputs
                            unsigned-byte-p integer-range-p (:e fq468-shell-tape-count-ports-fsm-output-map)
                            (:e fq468-shell-tape-count-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take fq468-tape-pin fq468-head-tape-pin fq468-tape-watched-word
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
