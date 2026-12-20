(in-package "SV")

(include-book "embedding-shell-service-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-queue-tracking"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-response-only-handshake-algebra
    :svtv fq468-embedding-memory-edge :svtv-spec fq468-embedding-memory-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((owner 1) (rsp-ready 1) (queue-valid 1))
    :unsigned-byte-hyps t :output-vars (reader-rsp-valid queue-rsp-ready)
    :concl (and (equal reader-rsp-valid 1) (equal queue-rsp-ready 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-owned-shell-response-is-accepted-by-the-embedding-reader
    :svtv-spec-thmname fq468-embedding-response-only-handshake-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-embedding-memory-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-embedding-memory-edge-fsm-output-map))) (nth k outs)))

(defund fq468-embedding-reader-reply-clock (k envs outs)
  (and (fq468-clock (fq468-embedding-memory-edge-fsm-constraints) k envs outs)
       (equal (fq468-embedding-memory-pin 'owner-seen k outs) 1)
       (equal (fq468-embedding-memory-pin 'rsp-ready-seen k outs) 1)
       (equal (fq468-embedding-memory-pin 'queue-valid-seen k outs) 1)))

(local (defthm fq468-embedding-reader-response-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-embedding-reader-and-response-fifo-observe-the-same-retired-word
  (and (equal (fq468-q2-outgoing :response k outs)
              (cons (fq468-embedding-memory-pin 'reader-fault k outs)
                    (fq468-embedding-memory-pin 'reader-data k outs)))
       (implies (fq468-embedding-reader-reply-clock k envs (fq468-outputs envs initst))
                (equal (fq468-embedding-memory-pin 'reader-rsp-valid k (fq468-outputs envs initst)) 1)))
  :hints (("Goal"
           :use ((:instance fq468-g50-owned-shell-response-is-accepted-by-the-embedding-reader (base-cycle k))
                 (:instance fq468-embedding-reader-response-sample-has-no-overrides (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-embedding-reader-reply-clock fq468-embedding-memory-pin fq468-q2-outgoing
                            fq468-q2-pin fq468-q2-map fq468-clock fq468-outputs
                            fq468-embedding-memory-edge-fsm-output-map fq468-rsp-queue-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-embedding-response-history-starts-with-a-qualified-shell-fifo-clock
  (implies (fq468-q2-admitted-record-retires :response n k envs outs)
           (and (fq468-q2-live-clock :response k envs outs)
                (fq468-q2-physical-ring-ok :response k outs)))
  :hints (("Goal" :in-theory (enable fq468-q2-admitted-record-retires)))
  :rule-classes nil))

(defthm fq468-g50-model-service-reply-reaches-the-embedding-reader-through-the-shell
  (let* ((outs (fq468-outputs envs initst))
         (response (fq468-after-clocks owner-clocks (+ 2 k)))
         (accept (fq468-after-clocks fifo-clocks (+ 2 response))))
    (implies (and (fq468-shell-service-request-clock k envs outs)
                  (fq468-owner-request-reaches-response-head owner-clocks k envs outs)
                  (fq468-shell-service-response-clock response envs outs)
                  (fq468-q2-admitted-record-retires :response fifo-clocks response envs outs)
                  (fq468-embedding-reader-reply-clock accept envs outs))
             (and (equal (fq468-embedding-memory-pin 'reader-rsp-valid accept outs) 1)
                  (equal (fq468-embedding-memory-pin 'rsp-ready-seen accept outs) 1)
                  (equal (fq468-embedding-memory-pin 'reader-fault accept outs) (fq468-model-service-pin 'response-fault response outs))
                  (equal (fq468-embedding-memory-pin 'reader-data accept outs) (fq468-model-service-pin 'response-data response outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-model-response-of-a-tracked-shell-request-enters-the-shell-fifo (n owner-clocks))
                 (:instance fq468-embedding-response-history-starts-with-a-qualified-shell-fifo-clock
                   (n fifo-clocks) (k (fq468-after-clocks owner-clocks (+ 2 k))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-shell-fifo-retirement-keeps-the-tracked-admitted-record
                   (kind :response) (n fifo-clocks) (k (fq468-after-clocks owner-clocks (+ 2 k))))
                 (:instance fq468-embedding-reader-and-response-fifo-observe-the-same-retired-word
                   (k (fq468-after-clocks fifo-clocks (+ 2 (fq468-after-clocks owner-clocks (+ 2 k)))))
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-embedding-reader-reply-clock)
                           (fq468-outputs fq468-after-clocks fq468-shell-service-request-clock
                            fq468-q2-admitted-record-retires
                            fq468-shell-service-response-clock fq468-owner-request-reaches-response-head
                            fq468-embedding-memory-pin fq468-model-service-pin fq468-q2-incoming fq468-q2-outgoing
                            fq468-q2-record-survives fq468-q2-rank-after fq468-q2-pin fq468-q2-pending
                            fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-q2-defined-queue fq468-clock))
           :do-not-induct t))
  :rule-classes nil)
