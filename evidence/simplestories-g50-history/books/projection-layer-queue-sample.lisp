(in-package "SV")

(include-book "projection-layer-request-queue-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "projection-layer-response-queue-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-layer-q2-map (kind)
  (if (eq kind :request) (fq468-layer-req-queue-edge-fsm-output-map) (fq468-layer-rsp-queue-edge-fsm-output-map)))

(defund fq468-layer-q2-constraints (kind)
  (if (eq kind :request) (fq468-layer-req-queue-edge-fsm-constraints) (fq468-layer-rsp-queue-edge-fsm-constraints)))

(defund fq468-layer-q2-pin (kind key k outs)
  (lhs-eval-zx (cadr (hons-get key (fq468-layer-q2-map kind))) (nth k outs)))

(defund fq468-layer-q2-record (kind slot k outs)
  (if (eq kind :request)
      (fq468-q2-slot 19 slot (fq468-layer-q2-pin kind 'address-mem-seen k outs))
    (cons (fq468-q2-slot 1 slot (fq468-layer-q2-pin kind 'fault-mem-seen k outs))
          (fq468-q2-slot 256 slot (fq468-layer-q2-pin kind 'word-mem-seen k outs)))))

(defund fq468-layer-q2-incoming (kind k outs)
  (if (eq kind :request)
      (fq468-layer-q2-pin kind 'address-seen k outs)
    (cons (fq468-layer-q2-pin kind 'fault-seen k outs) (fq468-layer-q2-pin kind 'word-seen k outs))))

(defund fq468-layer-q2-outgoing (kind k outs)
  (if (eq kind :request)
      (fq468-layer-q2-pin kind 'address-out k outs)
    (cons (fq468-layer-q2-pin kind 'fault-out k outs) (fq468-layer-q2-pin kind 'word-out k outs))))

(defund fq468-layer-q2-pending (kind k outs)
  (fq468-q2-view (fq468-layer-q2-pin kind 'count-seen k outs)
                 (fq468-layer-q2-pin kind 'rd-seen k outs)
                 (fq468-layer-q2-record kind 0 k outs) (fq468-layer-q2-record kind 1 k outs)))

(defund fq468-layer-q2-physical-ring-ok (kind k outs)
  (fq468-q2-ring-ok (fq468-layer-q2-pin kind 'count-seen k outs)
                    (fq468-layer-q2-pin kind 'wr-seen k outs)
                    (fq468-layer-q2-pin kind 'rd-seen k outs)))

(defund fq468-layer-q2-defined-record (kind record)
  (if (eq kind :request)
      (integerp record)
    (and (consp record) (integerp (car record)) (integerp (cdr record)))))

(defun fq468-layer-q2-defined-queue (kind pending)
  (if (endp pending)
      (equal pending nil)
    (and (fq468-layer-q2-defined-record kind (car pending))
         (fq468-layer-q2-defined-queue kind (cdr pending)))))

(defund fq468-layer-q2-reset-samples (kind reset k outs)
  (and (equal (fq468-layer-q2-pin kind 'reset-seen k outs) reset)
       (equal (fq468-layer-q2-pin kind 'rise-reset-seen (+ 1 k) outs) reset)
       (equal (fq468-layer-q2-pin kind 'after-reset-seen (+ 2 k) outs) reset)))

(defund fq468-layer-q2-live-clock (kind k envs outs)
  (and (fq468-clock (fq468-layer-q2-constraints kind) k envs outs)
       (fq468-layer-q2-reset-samples kind 1 k outs)
       (unsigned-byte-p 1 (fq468-layer-q2-pin kind 'valid-seen k outs))
       (unsigned-byte-p 1 (fq468-layer-q2-pin kind 'ready-seen k outs))
       (implies (equal (fq468-layer-q2-pin kind 'push-seen k outs) 1)
                (fq468-layer-q2-defined-record kind (fq468-layer-q2-incoming kind k outs)))))

(local (defthm fq468-layer-q2-clock-index
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-layer-q2-repeated-register-probes-agree
  (and (equal (fq468-layer-q2-pin kind 'next-count k outs) (fq468-layer-q2-pin kind 'count-seen k outs))
       (equal (fq468-layer-q2-pin kind 'next-wr k outs) (fq468-layer-q2-pin kind 'wr-seen k outs))
       (equal (fq468-layer-q2-pin kind 'next-rd k outs) (fq468-layer-q2-pin kind 'rd-seen k outs))
       (implies (eq kind :request)
                (equal (fq468-layer-q2-pin kind 'next-address-mem k outs)
                       (fq468-layer-q2-pin kind 'address-mem-seen k outs)))
       (implies (not (eq kind :request))
                (and (equal (fq468-layer-q2-pin kind 'next-fault-mem k outs)
                            (fq468-layer-q2-pin kind 'fault-mem-seen k outs))
                     (equal (fq468-layer-q2-pin kind 'next-word-mem k outs)
                            (fq468-layer-q2-pin kind 'word-mem-seen k outs)))))
  :hints (("Goal" :cases ((eq kind :request))
           :in-theory (enable fq468-layer-q2-pin fq468-layer-q2-map)))))

(defmacro fq468-layer-q2-edge-theory (&rest names)
  `(e/d (fq468-outputs fq468-clock fq468-layer-q2-pin fq468-layer-q2-map fq468-layer-q2-constraints
         fq468-layer-q2-reset-samples ,@names)
        (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
         4vec 4vec-part-select 4vec->upper 4vec->lower
         svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval)))

(defthm fq468-g50-layer-model-queues-start-a-new-empty-history-on-reset
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-clock (fq468-layer-q2-constraints kind) k envs outs)
                  (fq468-layer-q2-reset-samples kind 0 k outs))
             (and (fq468-layer-q2-physical-ring-ok kind (+ 2 k) outs)
                  (equal (fq468-layer-q2-pending kind (+ 2 k) outs) nil))))
  :hints (("Goal" :cases ((eq kind :request))
           :use (fq468-layer-q2-clock-index
                 (:instance fq468-g50-layer-req-queue-clears-on-reset
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-layer-rsp-queue-clears-on-reset
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (fq468-layer-q2-edge-theory fq468-layer-q2-physical-ring-ok fq468-q2-ring-ok fq468-layer-q2-pending)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-layer-q2-count-has-the-physical-width
  (implies (and (natp count) (<= count 2))
           (unsigned-byte-p 2 count))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defthm fq468-layer-q2-physical-control-step
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-layer-q2-pin kind 'count-seen k outs))
         (wr (fq468-layer-q2-pin kind 'wr-seen k outs))
         (rd (fq468-layer-q2-pin kind 'rd-seen k outs))
         (push (fq468-q2-push count (fq468-layer-q2-pin kind 'valid-seen k outs)))
         (pop (fq468-q2-pop count (fq468-layer-q2-pin kind 'ready-seen k outs))))
    (implies (and (fq468-layer-q2-live-clock kind k envs outs)
                  (fq468-layer-q2-physical-ring-ok kind k outs))
             (and (equal (fq468-layer-q2-pin kind 'push-seen k outs) push)
                  (equal (fq468-layer-q2-pin kind 'pop-seen k outs) pop)
                  (equal (fq468-layer-q2-pin kind 'count-seen (+ 2 k) outs) (+ (- count pop) push))
                  (equal (fq468-layer-q2-pin kind 'wr-seen (+ 2 k) outs) (fq468-q2-next-pointer wr push))
                  (equal (fq468-layer-q2-pin kind 'rd-seen (+ 2 k) outs) (fq468-q2-next-pointer rd pop)))))
  :hints (("Goal" :cases ((eq kind :request))
           :use (fq468-layer-q2-clock-index
                 (:instance fq468-layer-q2-count-has-the-physical-width
                   (count (fq468-layer-q2-pin kind 'count-seen k (fq468-outputs envs initst))))
                 (:instance fq468-g50-layer-req-queue-control-step
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-layer-rsp-queue-control-step
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (fq468-layer-q2-edge-theory fq468-layer-q2-live-clock fq468-q2-ring-ok fq468-layer-q2-physical-ring-ok)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-layer-q2-observed-rails
  (let ((addr (fq468-layer-q2-pin :request 'address-mem-seen k outs))
        (addr-in (fq468-layer-q2-pin :request 'address-seen k outs))
        (fault (fq468-layer-q2-pin :response 'fault-mem-seen k outs))
        (fault-in (fq468-layer-q2-pin :response 'fault-seen k outs))
        (word (fq468-layer-q2-pin :response 'word-mem-seen k outs))
        (word-in (fq468-layer-q2-pin :response 'word-seen k outs)))
    (and (unsigned-byte-p 38 (4vec->upper addr)) (unsigned-byte-p 38 (4vec->lower addr))
         (unsigned-byte-p 19 (4vec->upper addr-in)) (unsigned-byte-p 19 (4vec->lower addr-in))
         (unsigned-byte-p 2 (4vec->upper fault)) (unsigned-byte-p 2 (4vec->lower fault))
         (unsigned-byte-p 1 (4vec->upper fault-in)) (unsigned-byte-p 1 (4vec->lower fault-in))
         (unsigned-byte-p 512 (4vec->upper word)) (unsigned-byte-p 512 (4vec->lower word))
         (unsigned-byte-p 256 (4vec->upper word-in)) (unsigned-byte-p 256 (4vec->lower word-in))))
  :hints (("Goal" :in-theory (enable fq468-layer-q2-pin fq468-layer-q2-map lhs-eval-zx 4vec-concat 4vec-zero-ext)))
  :rule-classes nil))

(local (defthm fq468-layer-q2-4vec-from-its-combined-rails
  (equal (4vec (4vec->upper x) (4vec->lower x)) (4vec-fix x))
  :hints (("Goal" :use 4vec-fix-is-4vec-of-fields))))

(defthm fq468-layer-q2-pop-provides-the-head
  (let* ((outs (fq468-outputs envs initst))
         (rd (fq468-layer-q2-pin kind 'rd-seen k outs)))
    (implies (and (fq468-clock (fq468-layer-q2-constraints kind) k envs outs)
                  (fq468-layer-q2-physical-ring-ok kind k outs)
                  (fq468-layer-q2-defined-record kind (fq468-layer-q2-record kind rd k outs)))
             (equal (fq468-layer-q2-outgoing kind k outs) (fq468-layer-q2-record kind rd k outs))))
  :hints (("Goal" :cases ((eq kind :request))
           :use (fq468-layer-q2-clock-index
                 (:instance fq468-layer-q2-observed-rails (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-layer-req-queue-address-head (base-cycle k)
                   (hi (4vec->upper (fq468-layer-q2-pin :request 'address-mem-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-layer-q2-pin :request 'address-mem-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-layer-rsp-queue-fault-head (base-cycle k)
                   (hi (4vec->upper (fq468-layer-q2-pin :response 'fault-mem-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-layer-q2-pin :response 'fault-mem-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-layer-rsp-queue-word-head (base-cycle k)
                   (hi (4vec->upper (fq468-layer-q2-pin :response 'word-mem-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-layer-q2-pin :response 'word-mem-seen k (fq468-outputs envs initst))))))
           :in-theory (fq468-layer-q2-edge-theory fq468-layer-q2-outgoing fq468-layer-q2-record fq468-layer-q2-defined-record
                                           fq468-layer-q2-physical-ring-ok fq468-q2-ring-ok)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-layer-q2-next-record (kind slot k outs)
  (if (and (equal (fq468-layer-q2-pin kind 'push-seen k outs) 1)
           (equal (fq468-layer-q2-pin kind 'wr-seen k outs) slot))
      (fq468-layer-q2-incoming kind k outs)
    (fq468-layer-q2-record kind slot k outs)))

(local (defthm fq468-layer-q2-equal-from-both-rails
  (implies (and (4vec-p a) (4vec-p b)
                (equal (4vec->upper a) (4vec->upper b))
                (equal (4vec->lower a) (4vec->lower b)))
           (equal a b))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x a))
                        (:instance 4vec-fix-is-4vec-of-fields (x b)))))
  :rule-classes nil))

(defmacro fq468-layer-q2-bind-cell (name leaf kind memory input width slot)
  (let* ((outs '(fq468-outputs envs initst))
         (old (list 'fq468-layer-q2-pin kind (list 'quote memory) 'k outs))
         (datum (list 'fq468-layer-q2-pin kind (list 'quote input) 'k outs))
         (post (list 'fq468-layer-q2-pin kind (list 'quote memory) '(+ 2 k) outs))
         (expected
          `(if (and (equal (fq468-layer-q2-pin ,kind 'push-seen k ,outs) 1)
                     (equal (fq468-layer-q2-pin ,kind 'wr-seen k ,outs) ,slot))
                ,datum
              (fq468-q2-slot ,width ,slot ,old))))
    `(defthm ,name
       (implies (and (fq468-layer-q2-live-clock ,kind k envs ,outs)
                     (fq468-layer-q2-physical-ring-ok ,kind k ,outs)
                     (integerp ,expected))
                (equal (fq468-q2-slot ,width ,slot ,post) ,expected))
       :hints (("Goal"
                :use (fq468-layer-q2-clock-index
                      (:instance fq468-layer-q2-physical-control-step (kind ,kind))
                      (:instance fq468-layer-q2-observed-rails (outs ,outs))
                      (:instance fq468-layer-q2-count-has-the-physical-width
                        (count (fq468-layer-q2-pin ,kind 'count-seen k ,outs)))
                      (:instance fq468-layer-q2-equal-from-both-rails
                        (a (fq468-q2-slot ,width ,slot ,post))
                        (b ,expected))
                      (:instance ,leaf
                        (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                        (hi (4vec->upper ,old)) (lo (4vec->lower ,old))
                        (word-hi (4vec->upper ,datum)) (word-lo (4vec->lower ,datum))))
                :in-theory (fq468-layer-q2-edge-theory fq468-layer-q2-live-clock fq468-layer-q2-physical-ring-ok
                                                 fq468-q2-ring-ok fq468-q2-slot)
                :do-not-induct t))
       :rule-classes nil)))

(fq468-layer-q2-bind-cell fq468-layer-q2-request-cell-0 fq468-g50-layer-req-queue-address-cell-0
                   :request address-mem-seen address-seen 19 0)
(fq468-layer-q2-bind-cell fq468-layer-q2-request-cell-1 fq468-g50-layer-req-queue-address-cell-1
                   :request address-mem-seen address-seen 19 1)
(fq468-layer-q2-bind-cell fq468-layer-q2-fault-cell-0 fq468-g50-layer-rsp-queue-fault-cell-0
                   :response fault-mem-seen fault-seen 1 0)
(fq468-layer-q2-bind-cell fq468-layer-q2-fault-cell-1 fq468-g50-layer-rsp-queue-fault-cell-1
                   :response fault-mem-seen fault-seen 1 1)
(fq468-layer-q2-bind-cell fq468-layer-q2-response-cell-0 fq468-g50-layer-rsp-queue-word-cell-0
                   :response word-mem-seen word-seen 256 0)
(fq468-layer-q2-bind-cell fq468-layer-q2-response-cell-1 fq468-g50-layer-rsp-queue-word-cell-1
                   :response word-mem-seen word-seen 256 1)
