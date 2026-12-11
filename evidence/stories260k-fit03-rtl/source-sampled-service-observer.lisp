(in-package "SV")
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-phase-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-score-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-observed-sampler-command-effects (pre post edge)
  (append
    (case (s260-pin "rst_n" pre)
      (0 '((:reset))) (1 nil) (otherwise '((:unobserved-reset))))
    (case (s260-pin "clear" pre)
      (0 nil)
      (1 (list (list :invalidate edge) (list :rewind edge (s03-sampler-effect-rng post))))
      (otherwise '((:unobserved-clear))))
    (case (s260-pin "seed_write" pre)
      (0 nil)
      (1 (list (list :set-seed edge (s260-pin-word (s260-pin "pending_seed" pre) 128 nil)
                     (s03-sampler-effect-rng post))))
      (otherwise '((:unobserved-seed-write))))))

(defund s03-sampled-observer-next-ownership (pre post edge owner earlier-reads reads)
  (cond ((or (equal (s260-pin "rst_n" pre) 0) (equal (s260-pin "clear" pre) 1)
             (equal (s260-pin "done" pre) 1)) nil)
        ((and (equal (s260-pin "core_busy" pre) 0) (equal (s260-pin "core_busy" post) 1))
         (list edge nil))
        (t (list owner (append (if (equal (s260-core-pin "age" pre) 0) nil earlier-reads) reads)))))

(defund s03-observe-sampled-source-edge (prior pins edge ghost)
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv next pre post) (s03-work-edge env))
       (owner (car ghost))
       (earlier-reads (cadr ghost))
       ((mv core-pre core-post) (s03-core-effect-probe-pair env pre post))
       ((mv core reads tape) (s03-core-effect-observation core-pre core-post owner earlier-reads))
       (controls (s03-observed-sampler-command-effects pre post edge))
       (scores (s03-sampler-observed-score-effects prior pins (s260-source-configuration) owner))
       (sampling (s03-observed-sampler-phase-effects pre post owner))
       (tape-owner (if (equal (s260-pin "done" pre) 1) owner edge))
       (events (append controls core scores sampling (s260-effect-rows :write tape-owner tape)))
       (record (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) events))
       (ghost-next (s03-sampled-observer-next-ownership pre post edge owner earlier-reads reads)))
    (mv next record ghost-next)))

(defun s03-observed-sampled-source-trace (history prior edge ghost)
  (if (endp history) nil
    (b* (((mv next record ghost-next) (s03-observe-sampled-source-edge prior (car history) edge ghost)))
      (cons record (s03-observed-sampled-source-trace (cdr history) next (1+ (nfix edge)) ghost-next)))))

(defthmd s03-the-sampled-source-observer-produces-one-record-per-input-clock
  (equal (len (s03-observed-sampled-source-trace history prior edge ghost)) (len history))
  :hints (("Goal" :induct (s03-observed-sampled-source-trace history prior edge ghost)
           :in-theory (union-theories '(s03-observed-sampled-source-trace len endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
  (b* (((mv next record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv measured & post) (s03-trained-work-edge prior pins)))
    (and (equal next measured)
         (equal (car record) (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))))
         (true-listp record) (equal (len record) 2)))
  :hints (("Goal"
           :in-theory (e/d (s03-observe-sampled-source-edge s03-trained-work-edge)
                           (s03-work-edge s03-core-effect-probe-pair s03-core-effect-observation s03-observed-sampler-command-effects
                            s03-sampler-observed-score-effects s03-observed-sampler-phase-effects
                            s03-sampled-observer-next-ownership))
           :do-not-induct t)))
