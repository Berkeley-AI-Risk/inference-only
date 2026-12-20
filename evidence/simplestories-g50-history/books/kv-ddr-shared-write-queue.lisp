(in-package "SV")

(include-book "kv-ddr-shared-write-admission-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-shared-write-admission-hold-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-shared-write-contact-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-app-write-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-shared-queue-pin (stage name k outs)
  (fq468-projection-tile-pin
   name
   (case stage
     (admit (fq468-kv-ddr-shared-write-admission-ports-fsm-output-map))
     (hold (fq468-kv-ddr-shared-write-admission-hold-ports-fsm-output-map))
     (contact (fq468-kv-ddr-shared-write-contact-ports-fsm-output-map)))
   k outs))

(defund fq468-kv-ddr-shared-queue-head (address data k outs)
  (and (equal (fq468-kv-ddr-shared-queue-pin 'hold 'valid k outs) 1)
       (equal (fq468-kv-ddr-shared-queue-pin 'hold 'writing k outs) 1)
       (equal (fq468-kv-ddr-shared-queue-pin 'hold 'address k outs) address)
       (equal (fq468-kv-ddr-shared-queue-pin 'hold 'data k outs) data)))

(defund fq468-kv-ddr-shared-queue-admit-clock (k envs outs)
  (let* ((middle (+ 1 k))
         (pointer (fq468-kv-ddr-shared-queue-pin 'admit 'wr-seen k outs))
         (address (fq468-kv-ddr-shared-queue-pin 'admit 'address-seen k outs))
         (data (fq468-kv-ddr-shared-queue-pin 'admit 'data-seen k outs)))
    (and (fq468-clock (fq468-kv-ddr-shared-write-admission-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'count-seen k outs) 0)
         (unsigned-byte-p 1 pointer)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'rd-seen k outs) pointer)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'valid-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'valid-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'write-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'write-rise-seen middle outs) 1)
         (unsigned-byte-p 19 address)
         (unsigned-byte-p 256 data)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'address-rise-seen middle outs) address)
         (equal (fq468-kv-ddr-shared-queue-pin 'admit 'data-rise-seen middle outs) data))))

(defthm fq468-g50-kv-shared-queue-admits-the-actual-app-endpoint-write
  (let* ((outs (fq468-outputs envs initst))
         (address (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-address k outs))
         (data (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-data k outs)))
    (implies (fq468-kv-ddr-shared-queue-admit-clock k envs outs)
             (and (equal (fq468-kv-ddr-shared-queue-pin 'admit 'push k outs) 1)
                  (equal (fq468-kv-ddr-shared-queue-pin 'admit 'pop k outs) 0)
                  (fq468-kv-ddr-shared-queue-head address data (+ 2 k) outs)
                  (unsigned-byte-p 19 address) (unsigned-byte-p 256 data))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-shared-admission-queue-publishes-the-accepted-write-at-its-head
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-shared-queue-admit-clock fq468-kv-ddr-shared-queue-head
                 fq468-kv-ddr-shared-queue-pin fq468-kv-ddr-app-endpoint-write-pin
                 fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-shared-write-admission-ports-fsm-output-map
                 fq468-kv-ddr-shared-write-admission-hold-ports-fsm-output-map
                 fq468-kv-ddr-app-write-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-shared-queue-other-cell (width rd memory)
  (4vec-part-select (if (equal rd 1) width 0) width memory))

(defund fq468-kv-ddr-shared-queue-memory-qualifies (width rd head memory)
  (let ((other (fq468-kv-ddr-shared-queue-other-cell width rd memory)))
    (and (unsigned-byte-p width (4vec->upper other))
         (unsigned-byte-p width (4vec->lower other))
         (equal memory
                (fq468-kv-ddr-shared-queue-with-head
                 width rd head (4vec (4vec->upper other) (4vec->lower other)))))))

(defund fq468-kv-ddr-shared-queue-hold-clock (k envs outs)
  (let* ((middle (+ 1 k))
         (app-edge (fq468-kv-ddr-request-app-edge k envs))
         (ready (fq468-kv-ddr-shared-queue-pin 'hold 'ready-seen k outs))
         (rd (fq468-kv-ddr-shared-queue-pin 'hold 'rd-seen k outs))
         (address (fq468-kv-ddr-shared-queue-pin 'hold 'address k outs))
         (data (fq468-kv-ddr-shared-queue-pin 'hold 'data k outs)))
    (and (fq468-clock (fq468-kv-ddr-shared-write-admission-hold-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-shared-queue-pin 'hold 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'hold 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'hold 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'hold 'fault-low-seen k outs) 0)
         (equal (fq468-kv-ddr-shared-queue-pin 'hold 'fault-rise-seen middle outs) 0)
         (equal (fq468-kv-ddr-shared-queue-pin 'hold 'owner-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-queue-pin 'hold 'count-seen k outs) 1)
         (unsigned-byte-p 1 rd)
         (unsigned-byte-p 1 app-edge)
         (unsigned-byte-p 1 ready)
         (equal (fq468-kv-ddr-shared-queue-pin 'hold 'ready-rise-seen middle outs) ready)
         (fq468-kv-ddr-shared-command-waits app-edge ready)
         (unsigned-byte-p 19 address)
         (unsigned-byte-p 256 data)
         (fq468-kv-ddr-shared-queue-memory-qualifies
          1 rd 1 (fq468-kv-ddr-shared-queue-pin 'hold 'writes-seen k outs))
         (fq468-kv-ddr-shared-queue-memory-qualifies
          19 rd address (fq468-kv-ddr-shared-queue-pin 'hold 'addresses-seen k outs))
         (fq468-kv-ddr-shared-queue-memory-qualifies
          256 rd data (fq468-kv-ddr-shared-queue-pin 'hold 'words-seen k outs)))))

; The raw theorem treats the unselected cells as arbitrary four-valued data.
(defmacro fq468-kv-ddr-shared-queue-other-field (width memory rail)
  `(,rail (fq468-kv-ddr-shared-queue-other-cell
           ,width
           (fq468-kv-ddr-shared-queue-pin 'hold 'rd-seen k (fq468-outputs envs initst))
           (fq468-kv-ddr-shared-queue-pin 'hold ',memory k (fq468-outputs envs initst)))))

(defthm fq468-g50-kv-shared-queue-clock-keeps-its-head-without-a-backend-take
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-ddr-shared-queue-hold-clock k envs outs)
                  (fq468-kv-ddr-shared-queue-head address data k outs))
             (fq468-kv-ddr-shared-queue-head address data (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-shared-admission-keeps-its-owned-head-until-arbitration
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                   (address-in (fq468-kv-ddr-shared-queue-pin 'hold 'address k (fq468-outputs envs initst)))
                   (data-in (fq468-kv-ddr-shared-queue-pin 'hold 'data k (fq468-outputs envs initst)))
                   (wh (fq468-kv-ddr-shared-queue-other-field 1 writes-seen 4vec->upper))
                   (wl (fq468-kv-ddr-shared-queue-other-field 1 writes-seen 4vec->lower))
                   (ah (fq468-kv-ddr-shared-queue-other-field 19 addresses-seen 4vec->upper))
                   (al (fq468-kv-ddr-shared-queue-other-field 19 addresses-seen 4vec->lower))
                   (dh (fq468-kv-ddr-shared-queue-other-field 256 words-seen 4vec->upper))
                   (dl (fq468-kv-ddr-shared-queue-other-field 256 words-seen 4vec->lower))))
           :in-theory
           (e/d (fq468-kv-ddr-shared-queue-hold-clock fq468-kv-ddr-shared-queue-memory-qualifies
                 fq468-kv-ddr-shared-queue-pin fq468-kv-ddr-shared-queue-head fq468-kv-ddr-request-app-edge
                 fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-shared-write-admission-hold-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 unsigned-byte-p 4vec 4vec->upper 4vec->lower
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-ddr-shared-queue-hold-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-ddr-shared-queue-hold-clock k envs outs)
         (fq468-kv-ddr-shared-queue-hold-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-kv-shared-queue-keeps-the-admitted-write-through-arbitration-waits
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-ddr-shared-queue-hold-window n k envs outs)
                  (fq468-kv-ddr-shared-queue-head address data k outs))
             (fq468-kv-ddr-shared-queue-head address data (+ k (* 2 n)) outs)))
  :hints (("Goal"
           :induct (fq468-kv-ddr-shared-queue-hold-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-ddr-shared-queue-hold-clock fq468-kv-ddr-shared-queue-head)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-kv-shared-queue-clock-keeps-its-head-without-a-backend-take
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-shared-queue-contact-clock (k envs outs)
  (and (fq468-kv-ddr-response-low-sample
        (fq468-kv-ddr-shared-write-contact-ports-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq468-kv-ddr-shared-queue-pin 'contact 'valid-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-shared-queue-pin 'contact 'enabled-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-shared-queue-pin 'contact 'owner-seen k outs))
       (unsigned-byte-p 2 (fq468-kv-ddr-shared-queue-pin 'contact 'count-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-shared-queue-pin 'contact 'fault-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-shared-queue-pin 'contact 'ready-seen k outs))))

(defthm fq468-g50-kv-shared-queue-clock-pushes-on-admission-and-pops-on-backend-take
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-ddr-shared-queue-contact-clock k envs outs)
             (and (equal (fq468-kv-ddr-shared-queue-pin 'admit 'push k outs)
                         (fq468-kv-ddr-shared-queue-pin 'contact 'admitted k outs))
                  (equal (fq468-kv-ddr-shared-queue-pin 'admit 'pop k outs)
                         (fq468-kv-ddr-shared-queue-pin 'contact 'backend-take k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-shared-queue-contacts-are-the-app-admission-and-backend-take
                   (base-cycle k)))
           :in-theory
           (e/d (fq468-kv-ddr-shared-queue-contact-clock fq468-kv-ddr-shared-queue-pin
                 fq468-kv-ddr-response-low-sample fq468-outputs fq468-projection-tile-pin
                 fq468-kv-ddr-shared-write-contact-ports-fsm-output-map
                 fq468-kv-ddr-shared-write-admission-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
