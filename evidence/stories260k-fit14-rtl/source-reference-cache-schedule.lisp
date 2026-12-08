(in-package "SV")

(include-book "source-running-cache-storage" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cache-slot-range/cache-slot-range" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/nthcdr" :dir :system))
(local (in-theory (disable acl2::m5d-inflight acl2::tp-transaction acl2::tp-read acl2::tp-write
                           acl2::tp-value acl2::tp-cycle acl2::tp-slot acl2::tp-get)))

; Follow the cache-write destinations in the reference plan as each
; retiring instruction is removed from its remaining suffix.

(defun s260-cache-key-in-block-suffix-p (addr left block)
  (if (zp left) nil
    (b* ((decoded (acl2::tp-decode block (- (acl2::tp-count block) left))))
      (or (equal addr (acl2::tp-address (cadar decoded) (cadr decoded)))
          (s260-cache-key-in-block-suffix-p addr (1- left) block)))))

(defun s260-cache-key-in-plan-p (addr plan)
  (if (endp plan) nil
    (or (s260-cache-key-in-block-suffix-p addr (acl2::tp-count (car plan)) (car plan))
        (s260-cache-key-in-plan-p addr (cdr plan)))))

(defund s260-cache-key-in-remaining-plan-p (addr model)
  (b* ((plan (acl2::tp-get :plan model)))
    (and (consp plan)
         (or (s260-cache-key-in-block-suffix-p addr (- (acl2::tp-count (car plan)) (nfix (acl2::tp-get :index model))) (car plan))
             (s260-cache-key-in-plan-p addr (cdr plan))))))

(defthmd s260-cache-future-key-at-current-instruction
  (b* ((index (nfix (acl2::tp-get :index s)))
       (remaining (- (acl2::tp-count (car (acl2::tp-get :plan s))) index))
       (tx (acl2::m5d-inflight rom s)))
    (implies (posp remaining)
             (equal (s260-cache-key-in-block-suffix-p addr remaining (car (acl2::tp-get :plan s)))
                    (or (equal addr (nth 2 tx))
                        (s260-cache-key-in-block-suffix-p addr (1- remaining) (car (acl2::tp-get :plan s)))))))
  :hints (("Goal" :use s260-transaction-destination-of-current-decode
           :expand ((s260-cache-key-in-block-suffix-p addr (- (acl2::tp-count (car (acl2::tp-get :plan s)))
                                                             (nfix (acl2::tp-get :index s))) (car (acl2::tp-get :plan s))))
           :in-theory (enable s260-cold-current-decode posp))))

(defthmd s260-positive-distance-between-increasing-integers
  (implies (and (integerp lo) (integerp hi) (< lo hi))
           (posp (- hi lo)))
  :hints (("Goal" :in-theory (enable posp))))

(defthmd s260-live-reference-cursor-has-a-pending-instruction
  (implies (acl2::m5d-engine-valid rom s)
           (and (consp (acl2::tp-get :plan s))
                (posp (- (acl2::tp-count (car (acl2::tp-get :plan s))) (nfix (acl2::tp-get :index s))))))
  :hints (("Goal" :use (:instance s260-positive-distance-between-increasing-integers
                         (lo (nfix (acl2::tp-get :index s))) (hi (acl2::tp-count (car (acl2::tp-get :plan s)))))
           :in-theory (union-theories '(acl2::m5d-engine-valid (:type-prescription nfix)
                                       (:type-prescription acl2::tp-count)) (theory 'minimal-theory)))))

(defthmd s260-a-pending-cache-write-is-either-current-or-still-pending-after-the-reference-edge
  (b* ((model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
    (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
             (iff (s260-cache-key-in-remaining-plan-p addr s)
                  (or (s260-writes-this-scratch-key addr tx age)
                      (s260-cache-key-in-remaining-plan-p addr model)))))
  :hints (("Goal" :use (s260-service-cold-cursor-fields s260-cache-future-key-at-current-instruction
                         s260-live-reference-cursor-has-a-pending-instruction)
           :expand ((s260-cache-key-in-plan-p addr (cdr (acl2::tp-get :plan s)))
                    (:free (block) (s260-cache-key-in-block-suffix-p addr 0 block)))
           :cases ((equal (acl2::tp-get :age s) (1- (acl2::tp-slot (car (acl2::m5d-inflight rom s)))))
                   (equal (1+ (nfix (acl2::tp-get :index s))) (acl2::tp-count (car (acl2::tp-get :plan s)))))
           :in-theory (union-theories
             '(s260-cache-key-in-remaining-plan-p s260-writes-this-scratch-key iff endp atom
               (:type-prescription acl2::tp-count)
               (:e nfix) (:e equal) (:e binary-+) (:e zp) acl2::fold-consts-in-+
               acl2::distributivity-of-minus-over-+ acl2::inverse-of-+ acl2::commutativity-of-+
               acl2::commutativity-2-of-+ acl2::unicity-of-0 fix)
             (theory 'minimal-theory)))
          ("Goal'" :do-not-induct t)))

(defthmd s260-a-cache-key-with-a-pending-decode-is-found-in-the-block-suffix
  (b* ((decoded (acl2::tp-decode block index)) (count (acl2::tp-count block)))
    (implies (and (natp left) (natp index) (< index count) (<= (- count left) index)
                  (equal addr (acl2::tp-address (cadar decoded) (cadr decoded))))
             (s260-cache-key-in-block-suffix-p addr left block)))
  :hints (("Goal" :induct (s260-cache-key-in-block-suffix-p addr left block)
           :in-theory (e/d (s260-cache-key-in-block-suffix-p)
                           (acl2::tp-address acl2::tp-decode acl2::tp-count)))))

(defthmd s260-cache-key-in-member-block-occurs-in-the-plan
  (implies (and (member-equal block plan)
                (s260-cache-key-in-block-suffix-p addr (acl2::tp-count block) block))
           (s260-cache-key-in-plan-p addr plan))
  :hints (("Goal" :induct (s260-cache-key-in-plan-p addr plan)
           :in-theory (e/d (s260-cache-key-in-plan-p)
                           (s260-cache-key-in-block-suffix-p acl2::tp-count)))))

(defthmd s260-cache-key-in-appended-plan
  (iff (s260-cache-key-in-plan-p addr (append before after))
       (or (s260-cache-key-in-plan-p addr before) (s260-cache-key-in-plan-p addr after)))
  :hints (("Goal" :induct (s260-cache-key-in-plan-p addr before)
           :in-theory (e/d (s260-cache-key-in-plan-p binary-append)
                           (s260-cache-key-in-block-suffix-p acl2::tp-count)))))

(defthmd s260-kv-copy-decode-writes-the-selected-key-at-its-known-index
  (b* ((block (car (acl2::tp-attend ell pos)))
       (index (+ (* 2 coord) (if (eq bank :kc) 0 1)))
       (decoded (acl2::tp-decode block index)))
    (implies (and (member-equal bank '(:kc :vc)) (natp ell) (natp pos) (natp coord) (< coord 32))
             (equal (acl2::tp-address (cadar decoded) (cadr decoded)) (list bank ell pos coord))))
  :hints (("Goal" :cases ((eq bank :kc)) :use
             ((:instance acl2::s14-row-major-digits (acl2::r coord) (acl2::cols 2) (acl2::j 0))
              (:instance acl2::s14-row-major-digits (acl2::r coord) (acl2::cols 2) (acl2::j 1)))
           :in-theory (e/d (acl2::tp-attend acl2::tp-block acl2::tp-decode acl2::tp-loop-env acl2::tp-product
                            acl2::tp-address acl2::tp-index acl2::tp-indices acl2::tp-get)
                           (floor mod))
           :do-not-induct t)))

(defthmd s260-every-cache-copy-block-contains-a-store-to-each-of-its-keys
  (b* ((block (car (acl2::tp-attend ell pos))))
    (implies (and (member-equal bank '(:kc :vc)) (natp ell) (natp pos) (natp coord) (< coord 32))
             (s260-cache-key-in-block-suffix-p (list bank ell pos coord) (acl2::tp-count block) block)))
  :hints (("Goal" :use
             (s260-kv-copy-decode-writes-the-selected-key-at-its-known-index
              acl2::s14-cache-copy-block-count
              (:instance s260-a-cache-key-with-a-pending-decode-is-found-in-the-block-suffix
               (addr (list bank ell pos coord)) (block (car (acl2::tp-attend ell pos)))
               (left (acl2::tp-count (car (acl2::tp-attend ell pos))))
               (index (+ (* 2 coord) (if (eq bank :kc) 0 1)))))
           :in-theory (e/d (natp) (acl2::tp-attend acl2::tp-count acl2::tp-address acl2::tp-decode)))))

(defun s260-uncancelled-reference-compute-p (pins edge rom s)
  (if (endp pins) t
    (b* ((p (car pins)) ((mv model & &) (acl2::tp-cycle p edge rom s)))
      (and (equal p (list 1 (cadr p)))
           (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s))
           (s260-uncancelled-reference-compute-p (cdr pins) (1+ (nfix edge)) rom model)))))

(defthmd s260-reference-pending-cache-store-for-a-released-pin-pair
  (implies (and (equal p (list 1 (cadr p))) (acl2::m5d-engine-valid rom s)
                (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
           (iff (s260-cache-key-in-remaining-plan-p addr s)
                (or (s260-writes-this-scratch-key addr (acl2::m5d-inflight rom s) (acl2::tp-get :age s))
                    (s260-cache-key-in-remaining-plan-p addr (mv-nth 0 (acl2::tp-cycle p edge rom s))))))
  :hints (("Goal" :use (:instance s260-a-pending-cache-write-is-either-current-or-still-pending-after-the-reference-edge
                        (rx (cadr p)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-scheduled-cache-key-is-written-when-its-store-leaves-the-plan
  (implies (s260-uncancelled-reference-compute-p pins edge rom s)
           (iff (s260-cache-key-in-remaining-plan-p addr s)
                (or (s260-reference-cache-key-written-p addr pins edge rom s)
                    (s260-cache-key-in-remaining-plan-p addr (s260-reference-after-pins pins edge rom s)))))
  :hints (("Goal" :induct (s260-uncancelled-reference-compute-p pins edge rom s)
           :in-theory (union-theories
            '(s260-uncancelled-reference-compute-p s260-reference-cache-key-written-p s260-reference-after-pins
              iff atom endp)
            (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (:instance s260-reference-pending-cache-store-for-a-released-pin-pair (p (car pins)))
           :in-theory (union-theories
            '(s260-uncancelled-reference-compute-p s260-reference-cache-key-written-p s260-reference-after-pins
               iff atom endp)
            (theory 'minimal-theory)))))

(defthmd s260-cache-copy-block-occurs-in-its-reference-layer
  (member-equal (car (acl2::tp-attend ell pos)) (acl2::tp-layer ell pos))
  :hints (("Goal" :use (:instance acl2::s14-cache-copy-splits-the-real-layer (acl2::ell ell) (acl2::pos pos))
           :in-theory (disable acl2::tp-layer acl2::tp-attend nth nthcdr take))))

(defthmd s260-cache-copy-block-occurs-in-the-specified-reference-position
  (implies (and (natp ell) (< ell 5) (natp remaining) (<= (- 5 remaining) ell))
           (member-equal (car (acl2::tp-attend ell pos)) (acl2::tp-layers remaining pos)))
  :hints (("Goal" :induct (acl2::tp-layers remaining pos)
           :in-theory (e/d (acl2::tp-layers s260-cache-copy-block-occurs-in-its-reference-layer)
                           (acl2::tp-attend acl2::tp-layer)))))

(defthmd s260-cache-copy-block-occurs-in-its-position-in-the-first-plan
  (implies (and (natp ell) (< ell 5) (natp time) (natp start) (natp count)
                (<= start time) (< time (+ start count)))
           (member-equal (car (acl2::tp-attend ell time)) (acl2::tp-plan start count)))
  :hints (("Goal" :induct (acl2::tp-plan start count)
           :in-theory (e/d (acl2::tp-plan acl2::tp-position)
                           (acl2::tp-attend acl2::tp-layers acl2::tp-head)))
          ("Subgoal *1/2" :cases ((equal time start))
           :use (:instance s260-cache-copy-block-occurs-in-the-specified-reference-position
                  (remaining 5) (pos time)))))

(defthmd s260-the-first-reference-plan-schedules-every-cache-key-in-the-tape
  (b* ((addr (list bank ell time coord)))
    (implies (and (member-equal bank '(:kc :vc)) (natp ell) (< ell 5)
                  (natp time) (natp count) (< time count) (natp coord) (< coord 32))
             (s260-cache-key-in-plan-p addr (acl2::tp-plan 0 count))))
  :hints (("Goal" :use
             ((:instance s260-every-cache-copy-block-contains-a-store-to-each-of-its-keys (pos time))
              (:instance s260-cache-key-in-member-block-occurs-in-the-plan
                (addr (list bank ell time coord)) (block (car (acl2::tp-attend ell time))) (plan (acl2::tp-plan 0 count)))
              (:instance s260-cache-copy-block-occurs-in-its-position-in-the-first-plan (start 0)))
           :in-theory (disable s260-cache-key-in-plan-p s260-cache-key-in-block-suffix-p
                               acl2::tp-plan acl2::tp-attend acl2::tp-count))))

(defthmd s260-template-without-cache-bank-excludes-a-selected-instruction-destination
  (implies (and bank (acl2::s14-body-does-not-write-bank body bank))
           (not (equal (caadr (nth i body)) bank)))
  :hints (("Goal" :induct (nth i body) :in-theory (enable acl2::s14-body-does-not-write-bank nth))))

(defthmd s260-decoded-block-without-writes-to-a-bank-excludes-its-cache-keys
  (b* ((dec (acl2::tp-decode block i)))
    (implies (and (car addr) (acl2::s14-body-does-not-write-bank (cadr block) (car addr)))
             (not (equal addr (acl2::tp-address (cadar dec) (cadr dec))))))
  :hints (("Goal" :use ((:instance s260-template-without-cache-bank-excludes-a-selected-instruction-destination
                         (i (mod (nfix i) (max 1 (len (cadr block)))))
                         (bank (car addr)) (body (cadr block)))
                        (:instance s260-destination-address-bank-survives-resolution
                         (dst (cadar (acl2::tp-decode block i))) (idx (cadr (acl2::tp-decode block i)))))
           :in-theory (e/d (acl2::tp-decode) (acl2::tp-address acl2::s14-body-does-not-write-bank floor mod)))))

(defthmd s260-block-without-writes-to-a-bank-has-no-pending-key-in-it
  (implies (and (car addr) (acl2::s14-body-does-not-write-bank (cadr block) (car addr)))
           (not (s260-cache-key-in-block-suffix-p addr left block)))
  :hints (("Goal" :induct (s260-cache-key-in-block-suffix-p addr left block)
           :in-theory (e/d (s260-cache-key-in-block-suffix-p
                            s260-decoded-block-without-writes-to-a-bank-excludes-its-cache-keys)
                           (acl2::tp-address acl2::tp-decode acl2::tp-count acl2::s14-body-does-not-write-bank)))
          ("Subgoal *1/2" :use (:instance s260-decoded-block-without-writes-to-a-bank-excludes-its-cache-keys
                             (i (- (acl2::tp-count block) left))))))

(defthmd s260-plan-without-writes-to-a-bank-has-no-pending-key-in-it
  (implies (and (car addr) (acl2::s14-plan-does-not-write-bank plan (car addr)))
           (not (s260-cache-key-in-plan-p addr plan)))
  :hints (("Goal" :induct (s260-cache-key-in-plan-p addr plan)
           :in-theory (e/d (s260-cache-key-in-plan-p acl2::s14-plan-does-not-write-bank
                            s260-block-without-writes-to-a-bank-has-no-pending-key-in-it)
                           (s260-cache-key-in-block-suffix-p acl2::tp-count acl2::s14-body-does-not-write-bank)))))

(defthmd s260-a-cache-copy-instruction-writes-only-its-own-layer-and-time
  (b* ((dec (acl2::tp-decode (car (acl2::tp-attend ell pos)) i))
       (dst (acl2::tp-address (cadar dec) (cadr dec))))
    (implies (and (natp ell) (natp pos))
             (and (equal (nth 1 dst) ell) (equal (nth 2 dst) pos))))
  :hints (("Goal" :cases ((equal (mod (nfix i) 2) 0))
           :use (:instance bitops::mod-to-loghead (n 1) (i (nfix i)))
           :in-theory (e/d (acl2::tp-attend acl2::tp-block acl2::tp-decode acl2::tp-address
                            acl2::tp-index acl2::tp-indices acl2::tp-get nth nfix natp)
                           (mod floor acl2::tp-loop-env)))))

(defthmd s260-a-cache-copy-block-for-a-different-layer-or-time-cannot-write-the-key
  (implies (and (natp ell) (natp pos)
                (or (not (equal (nth 1 addr) ell)) (not (equal (nth 2 addr) pos))))
           (not (s260-cache-key-in-block-suffix-p addr left (car (acl2::tp-attend ell pos)))))
  :hints (("Goal" :induct (s260-cache-key-in-block-suffix-p addr left (car (acl2::tp-attend ell pos)))
           :in-theory (e/d (s260-cache-key-in-block-suffix-p)
                           (acl2::tp-attend acl2::tp-decode acl2::tp-address acl2::tp-count)))
          ("Subgoal *1/2" :use (:instance s260-a-cache-copy-instruction-writes-only-its-own-layer-and-time
                             (i (- (acl2::tp-count (car (acl2::tp-attend ell pos))) left))))))

(defthmd s260-different-layer-or-time-excludes-cache-key-from-entire-layer
  (implies (and (member-equal (car addr) '(:kc :vc)) (natp ell) (natp pos)
                (or (not (equal (nth 1 addr) ell)) (not (equal (nth 2 addr) pos))))
           (not (s260-cache-key-in-plan-p addr (acl2::tp-layer ell pos))))
  :hints (("Goal" :do-not '(preprocess) :use
             ((:instance acl2::s14-cache-copy-splits-the-real-layer (acl2::ell ell) (acl2::pos pos))
              (:instance acl2::s14-cache-writes-occur-only-in-the-one-ingest-block
               (acl2::b (car addr)) (acl2::ell ell) (acl2::pos pos))
              (:instance s260-a-cache-copy-block-for-a-different-layer-or-time-cannot-write-the-key
               (left (acl2::tp-count (car (acl2::tp-attend ell pos))))))
           :in-theory (e/d (acl2::s14-cache-bank-p s260-cache-key-in-appended-plan
                             s260-plan-without-writes-to-a-bank-has-no-pending-key-in-it)
                           (acl2::tp-layer acl2::tp-attend acl2::s14-plan-does-not-write-bank)))))

(defthmd s260-later-layers-at-this-time-leave-earlier-cache-keys-alone
  (implies (and (member-equal (car addr) '(:kc :vc)) (natp pos) (natp remaining) (<= remaining 5)
                (natp (nth 1 addr))
                (or (not (equal (nth 2 addr) pos)) (< (nth 1 addr) (- 5 remaining))))
           (not (s260-cache-key-in-plan-p addr (acl2::tp-layers remaining pos))))
  :hints (("Goal" :induct (acl2::tp-layers remaining pos)
           :in-theory (e/d (acl2::tp-layers s260-cache-key-in-appended-plan
                             s260-different-layer-or-time-excludes-cache-key-from-entire-layer)
                           (acl2::tp-layer)))))

(defthmd s260-head-does-not-write-a-key-or-value-cache-bank
  (implies (member-equal bank '(:kc :vc))
           (acl2::s14-plan-does-not-write-bank (acl2::tp-head pos) bank))
  :hints (("Goal" :in-theory (enable acl2::tp-head acl2::tp-rms acl2::tp-block
                    acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank)
           :do-not-induct t)))

(defthmd s260-later-positions-have-no-store-to-an-earlier-time-cache-key
  (implies (and (natp start) (natp (nth 2 addr)) (< (nth 2 addr) start)
                (natp (nth 1 addr)) (member-equal (car addr) '(:kc :vc)))
           (not (s260-cache-key-in-plan-p addr (acl2::tp-plan start count))))
  :hints (("Goal" :induct (acl2::tp-plan start count)
           :in-theory (e/d (acl2::tp-plan acl2::tp-position acl2::tp-block s260-cache-key-in-appended-plan
                    s260-cache-key-in-plan-p s260-head-does-not-write-a-key-or-value-cache-bank
                    s260-plan-without-writes-to-a-bank-has-no-pending-key-in-it
                    s260-later-layers-at-this-time-leave-earlier-cache-keys-alone
                    s260-block-without-writes-to-a-bank-has-no-pending-key-in-it
                    acl2::s14-body-does-not-write-bank)
              (s260-cache-key-in-block-suffix-p acl2::tp-head acl2::tp-layer acl2::tp-layers)))))

(defthmd s260-plan-suffix-inherits-the-absence-of-writes-to-a-bank
  (implies (acl2::s14-plan-does-not-write-bank plan bank)
           (acl2::s14-plan-does-not-write-bank (nthcdr n plan) bank))
  :hints (("Goal" :induct (nthcdr n plan)
           :in-theory (enable nthcdr acl2::s14-plan-does-not-write-bank))))

(defthmd s260-the-rest-of-the-current-layer-after-cache-ingest-has-no-cache-writes
  (implies (and (or (equal pc 43) (equal pc 51)) (member-equal bank '(:kc :vc)))
           (acl2::s14-plan-does-not-write-bank
             (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)) bank))
  :hints (("Goal" :cases ((equal pc 43)) :use
             ((:instance acl2::s14-cache-writes-occur-only-in-the-one-ingest-block
               (acl2::b bank) (acl2::ell ell) (acl2::pos pos))
              (:instance s260-plan-suffix-inherits-the-absence-of-writes-to-a-bank
               (plan (nthcdr 16 (acl2::tp-layer ell pos))) (n 2))
              (:instance s260-plan-suffix-inherits-the-absence-of-writes-to-a-bank
               (plan (nthcdr 16 (acl2::tp-layer ell pos))) (n 6)))
           :in-theory (e/d (acl2::m5d-local-blocks acl2::m5d-region-blocks acl2::m5d-source-region
                             acl2::nthcdr-of-nthcdr acl2::s14-cache-bank-p)
                          (acl2::tp-layer acl2::s14-plan-does-not-write-bank)))))

(defthmd s260-the-remaining-attention-plan-has-no-store-to-the-cache-key-it-reads
  (implies (and (or (equal pc 43) (equal pc 51)) (natp ell) (< ell 5) (natp pos)
                (member-equal (car addr) '(:kc :vc)) (equal (nth 1 addr) ell)
                (natp (nth 2 addr)) (<= (nth 2 addr) pos))
           (not (s260-cache-key-in-plan-p addr (acl2::m5d-remaining-plan pc ell pos limit))))
  :hints (("Goal" :cases ((equal pc 43) (< pos limit)) :use
             ((:instance s260-the-rest-of-the-current-layer-after-cache-ingest-has-no-cache-writes
               (bank (car addr)))
              (:instance s260-later-layers-at-this-time-leave-earlier-cache-keys-alone
               (remaining (- 4 ell)))
              (:instance s260-later-positions-have-no-store-to-an-earlier-time-cache-key
               (start (1+ pos)) (count (- limit pos))))
           :in-theory (e/d (acl2::m5d-remaining-plan acl2::m5d-after-region acl2::m5d-after-position
                             s260-cache-key-in-appended-plan s260-head-does-not-write-a-key-or-value-cache-bank
                             s260-plan-without-writes-to-a-bank-has-no-pending-key-in-it)
                          (acl2::tp-head acl2::tp-layers acl2::tp-plan acl2::m5d-local-blocks
                           acl2::m5d-region-blocks acl2::s14-plan-does-not-write-bank)))))
