(in-package "SV")

(include-book "embedding-auth-bank-fill-route"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-fill-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-ddr-receive-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-capture"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-bank-route-sample (constraints k envs outs)
  (and (natp k) (< k (len envs))
       (lhprobe-constraintlist-overridemux-eval constraints (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))))

(defund fq468-bank-allocation-sample (bank route constraints k envs outs)
  (let ((page (fq468-auth-bank-pin route 'page-seen k outs))
        (ready (fq468-auth-bank-pin route 'begin-ready-seen k outs)))
    (and (fq468-bank-route-sample constraints k envs outs)
         (equal (fq468-auth-bank-pin route 'lock-seen k outs) 1)
         (equal (fq468-auth-bank-pin route 'fault-seen k outs) 0)
         (equal (fq468-auth-bank-pin route 'phase-seen k outs) 3)
         (unsigned-byte-p 11 page) (< page 1774) (equal (loghead 2 page) bank)
         (unsigned-byte-p 4 ready) (logbitp bank ready))))

(defund fq468-bank-fill-sample (bank route constraints k envs outs)
  (let ((page (fq468-auth-bank-pin route 'page-seen k outs))
        (size (fq468-auth-bank-pin route 'size-seen k outs))
        (issued (fq468-auth-bank-pin route 'issued-seen k outs))
        (received (fq468-auth-bank-pin route 'received-seen k outs)))
    (and (fq468-bank-route-sample constraints k envs outs)
         (equal (fq468-auth-bank-pin route 'lock-seen k outs) 1)
         (equal (fq468-auth-bank-pin route 'fault-seen k outs) 0)
         (equal (fq468-auth-bank-pin route 'phase-seen k outs) 4)
         (equal (fq468-auth-bank-pin route 'bank-phase-seen k outs) 1)
         (equal (fq468-auth-bank-pin route 'bank-fault-seen k outs) 0)
         (unsigned-byte-p 11 page) (< page 1774) (equal (loghead 2 page) bank)
         (unsigned-byte-p 8 size) (unsigned-byte-p 8 issued) (unsigned-byte-p 8 received)
         (<= received issued) (<= issued size) (<= size 128) (< 0 size)
         (unsigned-byte-p 1 (fq468-auth-bank-pin route 'valid-seen k outs))
         (unsigned-byte-p 1 (fq468-auth-bank-pin route 'error-seen k outs)))))

(defund fq468-bank-ddr-allocation-clock (bank route route-constraints state-map state-constraints k envs outs)
  (let ((page (fq468-ddr-fill-pin 'page-seen k outs))
        (phase (fq468-auth-bank-pin state-map 'phase-seen k outs)))
    (and (fq468-ddr-allocation-clock k envs outs)
         (fq468-clock state-constraints k envs outs)
         (fq468-bank-allocation-sample bank route route-constraints k envs outs)
         (fq468-bank-allocation-sample bank route route-constraints (+ 1 k) envs outs)
         (equal (fq468-ddr-fill-pin 'size-seen k outs) (if (equal page 1773) 118 128))
         (equal (fq468-auth-bank-pin state-map 'fault-seen k outs) 0)
         (equal (fq468-auth-bank-pin state-map 'rise-fault-seen (+ 1 k) outs) 0)
         (equal (fq468-auth-bank-pin state-map 'error-seen k outs) 0)
         (or (equal phase 0) (equal phase 9)))))

(defund fq468-bank-ddr-fill-clock (bank route route-constraints state-map state-constraints k envs outs)
  (and (fq468-ddr-fill-clock k envs outs)
       (fq468-clock state-constraints k envs outs)
       (fq468-bank-fill-sample bank route route-constraints k envs outs)
       (fq468-bank-fill-sample bank route route-constraints (+ 1 k) envs outs)
       (equal (fq468-auth-bank-pin state-map 'error-seen k outs) 0)
       (< (fq468-ddr-fill-pin 'received-seen k outs) (fq468-ddr-fill-pin 'size-seen k outs))))

(defund fq468-bank-ddr-counters-agree (state-map k outs)
  (and (equal (fq468-auth-bank-pin state-map 'page-seen k outs) (fq468-ddr-fill-pin 'page-seen k outs))
       (equal (fq468-auth-bank-pin state-map 'limit-seen k outs) (fq468-ddr-fill-pin 'size-seen k outs))
       (equal (fq468-auth-bank-pin state-map 'count-seen k outs) (fq468-ddr-fill-pin 'received-seen k outs))))

(defun fq468-bank-ddr-fill-window (n bank route route-constraints state-map state-constraints k envs outs)
  (if (zp n)
      t
    (and (fq468-bank-ddr-fill-clock bank route route-constraints state-map state-constraints k envs outs)
         (fq468-bank-ddr-fill-window (1- n) bank route route-constraints state-map state-constraints (+ 2 k) envs outs))))

(defthm fq468-bank-ddr-fill-window-qualifies-the-parent-clock-history
  (implies (fq468-bank-ddr-fill-window n bank route route-constraints state-map state-constraints k envs outs)
           (fq468-ddr-fill-window n k envs outs))
  :hints (("Goal"
           :induct (fq468-bank-ddr-fill-window n bank route route-constraints state-map state-constraints k envs outs)
           :in-theory (e/d (fq468-bank-ddr-fill-window fq468-bank-ddr-fill-clock fq468-ddr-fill-window)
                           (fq468-ddr-fill-clock fq468-bank-fill-sample fq468-clock fq468-ddr-fill-pin
                            fq468-auth-bank-pin))))
  :rule-classes nil)

(local (defthm fq468-bank-ddr-clock-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-bank-fill-sample-provides-state-and-limit
  (implies (fq468-bank-fill-sample bank route constraints k envs outs)
           (and (equal (fq468-auth-bank-pin route 'bank-phase-seen k outs) 1)
                (equal (fq468-auth-bank-pin route 'bank-fault-seen k outs) 0)
                (<= (fq468-auth-bank-pin route 'size-seen k outs) 128)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                          '(fq468-bank-fill-sample))))
  :rule-classes nil))

(local (defthm fq468-ddr-fill-clock-provides-reset-and-retains-receive-across-the-rise
  (implies (fq468-ddr-fill-clock k envs outs)
           (and (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
                (equal (fq468-ddr-fill-pin 'rise-receive-seen (+ 1 k) outs)
                       (fq468-ddr-fill-pin 'receive-seen k outs))
                (unsigned-byte-p 11 (fq468-ddr-fill-pin 'page-seen k outs))
                (unsigned-byte-p 8 (fq468-ddr-fill-pin 'size-seen k outs))
                (unsigned-byte-p 8 (fq468-ddr-fill-pin 'received-seen k outs))))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                          '(fq468-ddr-fill-clock))))
  :rule-classes nil))

(local (defthm fq468-ddr-receive-count-stays-within-its-page
  (implies (and (unsigned-byte-p 8 received) (unsigned-byte-p 8 size)
                (< received size) (unsigned-byte-p 1 receive))
           (<= (+ received receive) size))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)
                  :cases ((equal receive 1))))
  :rule-classes nil))

(defmacro fq468-prove-bank-ddr-counters (bank)
  (let* ((suffix (str::natstr bank))
         (route (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (route-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (state-map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-STATE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (state-constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-STATE-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (allocate (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-DDR-ALLOCATION-ASSIGNS-THE-SELECTED-BANK-" suffix) 'fq468))
         (fill-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-SELECTED-BANK-TAKES-EXACTLY-THE-ACCEPTED-DDR-RETURNS-" suffix) 'fq468))
         (routed (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-FILL-ROUTE-EXPOSES-THE-PHYSICAL-CONTACTS-" suffix) 'fq468))
         (aliases (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-FILL-STATE-AND-ROUTE-SHARE-PHYSICAL-CONTACTS-" suffix) 'fq468))
         (advanced (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-FILL-STATE-ADVANCES-THE-PHYSICAL-COUNT-" suffix) 'fq468))
         (allocation-routed (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-ALLOCATION-ROUTES-THE-PAGE-" suffix) 'fq468))
         (allocated (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-ALLOCATION-INSTALLS-THE-PAGE-" suffix) 'fq468))
         (allocation-aliases (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-ALLOCATION-PORTS-ARE-SHARED-" suffix) 'fq468))
         (start (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-ASSIGNMENT-STARTS-EMPTY-FILL-" suffix) 'fq468))
         (count (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-FILL-COUNTS-ACCEPTED-WORDS-" suffix) 'fq468))
         (base (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-DDR-AND-BANK-AGREE-AFTER-ALLOCATION-" suffix) 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-DDR-AND-BANK-AGREE-AFTER-A-FILL-CLOCK-" suffix) 'fq468))
         (window (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-DDR-COUNTERS-AGREE-THROUGH-A-FILL-WINDOW-" suffix) 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-ALLOCATED-BANK-FOLLOWS-THE-DDR-RECEIVE-COUNTER-" suffix) 'fq468)))
    `(progn
       (local (defthm ,allocation-routed
         (let ((route (,route)) (outs (fq468-outputs envs initst)))
           (implies (fq468-bank-allocation-sample ,bank route (,route-constraints) k envs outs)
                    (and (equal (fq468-auth-bank-pin route 'assign-page k outs) 1)
                         (unsigned-byte-p 11 (fq468-auth-bank-pin route 'page-seen k outs))
                         (< (fq468-auth-bank-pin route 'page-seen k outs) 1774))))
         :hints (("Goal"
                  :use ((:instance ,allocate (base-cycle k)))
                  :in-theory (e/d (fq468-bank-allocation-sample fq468-bank-route-sample
                                   fq468-auth-bank-pin fq468-outputs ,route)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                                   acl2::take-of-1 acl2::take-of-too-many
                                   svex-envlists-ovtestsimilar-is-an-equivalence loghead logbitp floor oddp))
                  :do-not-induct t))
         :rule-classes nil))
       (local (defthm ,allocated
         (let* ((pins (,state-map)) (outs (fq468-outputs envs initst))
                (phase (fq468-auth-bank-pin pins 'phase-seen k outs))
                (page (fq468-auth-bank-pin pins 'new-page-seen k outs)))
           (implies (and (fq468-clock (,state-constraints) k envs outs)
                         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
                         (equal (fq468-auth-bank-pin pins 'fault-seen k outs) 0)
                         (equal (fq468-auth-bank-pin pins 'rise-fault-seen (+ 1 k) outs) 0)
                         (equal (fq468-auth-bank-pin pins 'error-seen k outs) 0)
                         (equal (fq468-auth-bank-pin pins 'assign-seen k outs) 1)
                         (equal (fq468-auth-bank-pin pins 'rise-assign-seen (+ 1 k) outs) 1)
                         (or (equal phase 0) (equal phase 9))
                         (unsigned-byte-p 11 page) (< page 1774))
                    (and (equal (fq468-auth-bank-pin pins 'phase-seen (+ 2 k) outs) 1)
                         (equal (fq468-auth-bank-pin pins 'page-seen (+ 2 k) outs) page)
                         (equal (fq468-auth-bank-pin pins 'count-seen (+ 2 k) outs) 0)
                         (equal (fq468-auth-bank-pin pins 'limit-seen (+ 2 k) outs)
                                (if (equal page 1773) 118 128)))))
         :hints (("Goal"
                  :use (fq468-bank-ddr-clock-indices
                        (:instance ,start (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (fq468-clock fq468-auth-bank-pin fq468-outputs ,state-map)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                                   acl2::take-of-1 acl2::take-of-too-many
                                   svex-envlists-ovtestsimilar-is-an-equivalence loghead logbitp floor oddp))
                  :do-not-induct t))
         :rule-classes nil))
       (local (defthm ,allocation-aliases
         (let ((route (,route)) (pins (,state-map)))
           (and (equal (fq468-auth-bank-pin pins 'assign-seen k outs)
                       (fq468-auth-bank-pin route 'assign-page k outs))
                (equal (fq468-auth-bank-pin pins 'rise-assign-seen k outs)
                       (fq468-auth-bank-pin route 'assign-page k outs))
                (equal (fq468-auth-bank-pin pins 'new-page-seen k outs)
                       (fq468-ddr-fill-pin 'page-seen k outs))
                (equal (fq468-auth-bank-pin route 'page-seen k outs)
                       (fq468-ddr-fill-pin 'page-seen k outs))))
         :hints (("Goal" :in-theory (enable fq468-auth-bank-pin fq468-ddr-fill-pin ,route ,state-map
                                           fq468-auth-ddr-fill-control-fsm-output-map)))
         :rule-classes nil))
       (defthm ,base
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-bank-ddr-allocation-clock ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) k envs outs)
                    (and (fq468-bank-ddr-counters-agree (,state-map) (+ 2 k) outs)
                         (equal (fq468-auth-bank-pin (,state-map) 'phase-seen (+ 2 k) outs) 1))))
         :hints (("Goal"
                  :use (fq468-g50-ddr-allocation-retains-the-page-and-clears-the-counters
                        ,allocation-routed (:instance ,allocation-routed (k (+ 1 k))) ,allocated
                        (:instance ,allocation-aliases (outs (fq468-outputs envs initst)))
                        (:instance ,allocation-aliases (k (+ 1 k)) (outs (fq468-outputs envs initst))))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(fq468-bank-ddr-allocation-clock fq468-ddr-allocation-clock
                                 fq468-bank-ddr-counters-agree))
                  :do-not-induct t))
         :rule-classes nil)
       (local (defthm ,routed
         (b* ((outs (fq468-outputs envs initst))
              (route (,route))
              (constraints (,route-constraints))
              (receive (fq468-auth-bank-pin route 'receive k outs)))
           (implies (fq468-bank-fill-sample ,bank route constraints k envs outs)
                    (and (equal (fq468-auth-bank-pin route 'assign-page k outs) 0)
                         (equal (fq468-auth-bank-pin route 'take-word k outs) receive)
                         (equal (fq468-auth-bank-pin route 'write-enable k outs) receive)
                         (unsigned-byte-p 1 receive)
                         (implies (equal receive 1)
                                  (and (equal (fq468-auth-bank-pin route 'valid-seen k outs) 1)
                                       (equal (fq468-auth-bank-pin route 'error-seen k outs) 0))))))
         :hints (("Goal"
                  :use ((:instance ,fill-edge
                                   (base-cycle k)))
                  :in-theory (e/d (fq468-bank-fill-sample fq468-bank-route-sample
                                   fq468-auth-bank-pin fq468-outputs ,route)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                                   acl2::take-of-1 acl2::take-of-too-many
                                   svex-envlists-ovtestsimilar-is-an-equivalence loghead logbitp floor oddp))
                  :do-not-induct t))
         :rule-classes nil))
       (local (defthm ,advanced
         (b* ((outs (fq468-outputs envs initst))
              (pins (,state-map))
              (constraints (,state-constraints))
              (page (fq468-auth-bank-pin pins 'page-seen k outs))
              (count (fq468-auth-bank-pin pins 'count-seen k outs))
              (limit (fq468-auth-bank-pin pins 'limit-seen k outs))
              (take-word (fq468-auth-bank-pin pins 'take-seen k outs)))
           (implies (and (fq468-clock constraints k envs outs)
                         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
                         (equal (fq468-auth-bank-pin pins 'phase-seen k outs) 1)
                         (equal (fq468-auth-bank-pin pins 'fault-seen k outs) 0)
                         (equal (fq468-auth-bank-pin pins 'rise-fault-seen (+ 1 k) outs) 0)
                         (equal (fq468-auth-bank-pin pins 'error-seen k outs) 0)
                         (equal (fq468-auth-bank-pin pins 'assign-seen k outs) 0)
                         (equal (fq468-auth-bank-pin pins 'rise-assign-seen (+ 1 k) outs) 0)
                         (equal (fq468-auth-bank-pin pins 'rise-take-seen (+ 1 k) outs) take-word)
                         (unsigned-byte-p 11 page) (unsigned-byte-p 8 count)
                         (unsigned-byte-p 8 limit) (unsigned-byte-p 1 take-word)
                         (< count limit) (<= limit 128))
                    (and (equal (fq468-auth-bank-pin pins 'page-seen (+ 2 k) outs) page)
                         (equal (fq468-auth-bank-pin pins 'limit-seen (+ 2 k) outs) limit)
                         (equal (fq468-auth-bank-pin pins 'count-seen (+ 2 k) outs) (+ count take-word)))))
         :hints (("Goal"
                  :use (fq468-bank-ddr-clock-indices
                        (:instance ,count
                                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (fq468-clock fq468-auth-bank-pin fq468-outputs
                                   ,state-map)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                                   acl2::take-of-1 acl2::take-of-too-many
                                   svex-envlists-ovtestsimilar-is-an-equivalence loghead logbitp floor oddp))
                  :do-not-induct t))
         :rule-classes nil))
       (local (defthm ,aliases
         (let ((route (,route)) (state-map (,state-map)))
           (and (equal (fq468-auth-bank-pin state-map 'phase-seen k outs)
                       (fq468-auth-bank-pin route 'bank-phase-seen k outs))
                (equal (fq468-auth-bank-pin state-map 'fault-seen k outs)
                       (fq468-auth-bank-pin route 'bank-fault-seen k outs))
                (equal (fq468-auth-bank-pin state-map 'rise-fault-seen k outs)
                       (fq468-auth-bank-pin route 'bank-fault-seen k outs))
                (equal (fq468-auth-bank-pin state-map 'assign-seen k outs)
                       (fq468-auth-bank-pin route 'assign-page k outs))
                (equal (fq468-auth-bank-pin state-map 'rise-assign-seen k outs)
                       (fq468-auth-bank-pin route 'assign-page k outs))
                (equal (fq468-auth-bank-pin state-map 'take-seen k outs)
                       (fq468-auth-bank-pin route 'take-word k outs))
                (equal (fq468-auth-bank-pin state-map 'rise-take-seen k outs)
                       (fq468-auth-bank-pin route 'take-word k outs))
                (equal (fq468-ddr-fill-pin 'receive-seen k outs)
                       (fq468-auth-bank-pin route 'receive k outs))
                (equal (fq468-ddr-fill-pin 'rise-receive-seen k outs)
                       (fq468-auth-bank-pin route 'receive k outs))
                (equal (fq468-ddr-fill-pin 'size-seen k outs)
                       (fq468-auth-bank-pin route 'size-seen k outs))
                (equal (fq468-ddr-transfer-pin 'valid-seen k outs)
                       (fq468-auth-bank-pin route 'valid-seen k outs))
                (equal (fq468-ddr-transfer-pin 'error-seen k outs)
                       (fq468-auth-bank-pin route 'error-seen k outs))))
         :hints (("Goal" :in-theory (enable fq468-auth-bank-pin fq468-ddr-fill-pin fq468-ddr-transfer-pin
                                           ,state-map ,route fq468-auth-ddr-fill-control-fsm-output-map
                                           fq468-auth-ddr-edge-fsm-output-map)))
         :rule-classes nil))
       (defthm ,step
         (let* ((outs (fq468-outputs envs initst))
                (page (fq468-ddr-fill-pin 'page-seen k outs))
                (size (fq468-ddr-fill-pin 'size-seen k outs))
                (received (fq468-ddr-fill-pin 'received-seen k outs))
                (receive (fq468-ddr-fill-pin 'receive-seen k outs)))
           (implies (and (fq468-bank-ddr-fill-clock ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) k envs outs)
                         (fq468-bank-ddr-counters-agree (,state-map) k outs))
                    (and (fq468-bank-ddr-counters-agree (,state-map) (+ 2 k) outs)
                         (equal (fq468-ddr-fill-pin 'page-seen (+ 2 k) outs) page)
                         (equal (fq468-ddr-fill-pin 'size-seen (+ 2 k) outs) size)
                         (unsigned-byte-p 1 receive)
                         (equal (fq468-ddr-fill-pin 'received-seen (+ 2 k) outs) (+ received receive))
                         (<= (+ received receive) size)
                         (equal (fq468-auth-bank-pin (,route) 'write-enable k outs) receive)
                         (equal (fq468-auth-bank-pin (,route) 'write-enable (+ 1 k) outs) receive)
                         (implies (equal receive 1)
                                  (and (equal (fq468-ddr-transfer-pin 'valid-seen k outs) 1)
                                       (equal (fq468-ddr-transfer-pin 'error-seen k outs) 0))))))
         :hints (("Goal"
                  :use (fq468-g50-qualified-ddr-fill-clocks-issue-the-next-address-and-count-returns
                        (:instance fq468-ddr-fill-clock-provides-reset-and-retains-receive-across-the-rise
                          (outs (fq468-outputs envs initst)))
                        (:instance fq468-bank-fill-sample-provides-state-and-limit
                          (bank ,bank) (route (,route)) (constraints (,route-constraints))
                          (outs (fq468-outputs envs initst)))
                        (:instance fq468-bank-fill-sample-provides-state-and-limit
                          (bank ,bank) (route (,route)) (constraints (,route-constraints))
                          (k (+ 1 k)) (outs (fq468-outputs envs initst)))
                        ,routed
                        (:instance ,routed (k (+ 1 k)))
                        ,advanced
                        (:instance ,aliases (outs (fq468-outputs envs initst)))
                        (:instance ,aliases (k (+ 1 k)) (outs (fq468-outputs envs initst)))
                        (:instance fq468-ddr-receive-count-stays-within-its-page
                          (received (fq468-ddr-fill-pin 'received-seen k (fq468-outputs envs initst)))
                          (size (fq468-ddr-fill-pin 'size-seen k (fq468-outputs envs initst)))
                          (receive (fq468-ddr-fill-pin 'receive-seen k (fq468-outputs envs initst)))))
                  :in-theory (union-theories (theory 'minimal-theory)
                              '(fq468-bank-ddr-fill-clock fq468-bank-ddr-counters-agree))
                  :do-not-induct t))
         :rule-classes nil)
       (local (defthm ,window
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (fq468-bank-ddr-counters-agree (,state-map) k outs)
                         (fq468-bank-ddr-fill-window n ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) k envs outs))
                    (fq468-bank-ddr-counters-agree (,state-map) (fq468-after-clocks n k) outs)))
         :hints (("Goal"
                  :induct (fq468-bank-ddr-fill-window n ,bank (,route) (,route-constraints) (,state-map) (,state-constraints)
                                                      k envs (fq468-outputs envs initst))
                  :in-theory (e/d (fq468-bank-ddr-fill-window fq468-after-clocks)
                                  (fq468-outputs fq468-bank-ddr-fill-clock fq468-bank-ddr-counters-agree))
                  :do-not '(generalize eliminate-destructors))
                 ("Subgoal *1/2" :use ,step :do-not-induct t))
         :rule-classes nil))
       (defthm ,history
         (let ((outs (fq468-outputs envs initst)) (start (+ 2 k)))
           (implies (and (fq468-bank-ddr-allocation-clock ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) k envs outs)
                         (fq468-bank-ddr-fill-window n ,bank (,route) (,route-constraints) (,state-map) (,state-constraints) start envs outs))
                    (fq468-bank-ddr-counters-agree (,state-map) (fq468-after-clocks n start) outs)))
         :hints (("Goal"
                  :use (,base (:instance ,window (k (+ 2 k))))
                  :in-theory (disable fq468-outputs fq468-after-clocks fq468-bank-ddr-allocation-clock
                                      fq468-bank-ddr-fill-window fq468-bank-ddr-counters-agree)
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-bank-ddr-counters 0)
(fq468-prove-bank-ddr-counters 1)
(fq468-prove-bank-ddr-counters 2)
(fq468-prove-bank-ddr-counters 3)
