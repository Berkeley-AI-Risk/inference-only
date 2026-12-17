(in-package "SV")
(include-book "drain" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ z641-count-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst :hold 2))
   :overrides
   (("u_machine.app_runtime_release_q" arun :cond arun-test :output arun-seen)
    ("u_machine.u_boundary.core_release_q" crun :cond crun-test :output crun-seen)
    ("u_machine.u_boundary.app_release_q" drun :cond drun-test :output drun-seen)
    ("u_machine.u_machine.machine_release_q" mrun :cond mrun-test :output mrun-seen)
    ("u_machine.u_shared.u_backend.read_head_q" bhead :cond bhead-test :output bhead-seen)
    ("u_machine.u_shared.u_backend.read_tail_q" btail :cond btail-test :output btail-seen)
    ("u_machine.u_shared.u_backend.read_count_q" bcount :cond bcount-test :output bcount-seen)
    ("u_machine.u_shared.u_backend.read_nonempty_q" bnon :cond bnon-test :output bnon-seen)
    ("u_machine.u_shared.u_backend.read_space_q" bspace :cond bspace-test :output bspace-seen)
    ("u_machine.u_boundary.core_outstanding_q" outstanding :cond outstanding-test :output outstanding-seen)
    ("u_machine.u_boundary.core_epoch_q" dep :cond dep-test :output dep-seen)
    ("u_machine.u_boundary.core_clear_seen_q" seen :cond seen-test :output seen-seen)
    ("u_machine.u_boundary.core_clear_pending_q" pending :cond pending-test :output pending-seen)
    ("u_machine.u_boundary.core_clear_drained_o" drain :cond drain-test :output drain-seen)
    ("u_machine.u_boundary.response_fifo_i.write_binary_q" wb :cond wb-test :output wb-seen)
    ("u_machine.u_boundary.response_fifo_i.write_gray_q" wg :cond wg-test :output wg-seen)
    ("u_machine.u_boundary.response_fifo_i.write_full_q" wf :cond wf-test :output wf-seen)
    ("u_machine.u_boundary.response_fifo_i.read_binary_q" rb :cond rb-test :output rb-seen)
    ("u_machine.u_boundary.response_fifo_i.read_gray_q" rg :cond rg-test :output rg-seen)
    ("u_machine.u_boundary.response_fifo_i.read_gray_sync1_q" rsone :cond rsone-test :output rsone-seen)
    ("u_machine.u_boundary.response_fifo_i.read_gray_sync2_q" rstwo :cond rstwo-test :output rstwo-seen)
    ("u_machine.u_boundary.response_fifo_i.write_gray_sync1_q" wsone :cond wsone-test :output wsone-seen)
    ("u_machine.u_boundary.response_fifo_i.write_gray_sync2_q" wstwo :cond wstwo-test :output wstwo-seen)
    ("u_machine.u_boundary.response_fifo_i.m_valid_q" mv :cond mv-test :output mv-seen)
    ("u_machine.model_lock_core_sync_q" lockcore :cond lockcore-test :output lockcore-seen)
    ("u_machine.u_machine.root_terminal" rootbad :cond rootbad-test :output rootbad-seen)
    ("u_machine.u_shared.u_backend.read_issue" issue :cond issue-test :output issue-seen)
    ("u_machine.u_shared.u_backend.returning" ret :cond ret-test :output ret-seen)
    ("u_machine.u_boundary.request_take" adm :cond adm-test :output adm-seen)
    ("u_machine.u_boundary.response_take" take :cond take-test :output take-seen)
    ("u_machine.u_boundary.response_fifo_i.source_push" push :cond push-test :output push-seen)
    ("u_machine.u_boundary.response_fifo_i.destination_pop" pop :cond pop-test :output pop-seen)
    ("u_fixed_uart.clear_command_q" clr :cond clr-test :output clr-seen)
    ("u_machine.u_shared.u_backend.enabled" ben :cond ben-test :output ben-seen)))
  (:label rise :inputs (("core_clk_i" 1) ("app_clk_i" 1)))
  (:label after :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst-after))
   :outputs
   (("u_machine.app_runtime_release_q" new-arun)
    ("u_machine.u_boundary.core_release_q" new-crun)
    ("u_machine.u_boundary.app_release_q" new-drun)
    ("u_machine.u_machine.machine_release_q" new-mrun)
    ("u_machine.u_shared.u_backend.read_head_q" new-bhead)
    ("u_machine.u_shared.u_backend.read_tail_q" new-btail)
    ("u_machine.u_shared.u_backend.read_count_q" new-bcount)
    ("u_machine.u_shared.u_backend.read_nonempty_q" new-bnon)
    ("u_machine.u_shared.u_backend.read_space_q" new-bspace)
    ("u_machine.u_boundary.core_outstanding_q" new-outstanding)
    ("u_machine.u_boundary.core_epoch_q" new-dep)
    ("u_machine.u_boundary.core_clear_seen_q" new-seen)
    ("u_machine.u_boundary.core_clear_pending_q" new-pending)
    ("u_machine.u_boundary.core_clear_drained_o" new-drain)
    ("u_machine.u_boundary.response_fifo_i.write_binary_q" new-wb)
    ("u_machine.u_boundary.response_fifo_i.write_gray_q" new-wg)
    ("u_machine.u_boundary.response_fifo_i.write_full_q" new-wf)
    ("u_machine.u_boundary.response_fifo_i.read_binary_q" new-rb)
    ("u_machine.u_boundary.response_fifo_i.read_gray_q" new-rg)
    ("u_machine.u_boundary.response_fifo_i.read_gray_sync1_q" new-rsone)
    ("u_machine.u_boundary.response_fifo_i.read_gray_sync2_q" new-rstwo)
    ("u_machine.u_boundary.response_fifo_i.write_gray_sync1_q" new-wsone)
    ("u_machine.u_boundary.response_fifo_i.write_gray_sync2_q" new-wstwo)
    ("u_machine.u_boundary.response_fifo_i.m_valid_q" new-mv)))))


; The ledger uses accepted events. RA and TC are outstanding raw and
; typed reads/requests. F counts FIFO rows not yet popped. RP counts
; pops mod 8. U,V and X,Y are the last two pushes and pops.
(defund z641-range (l)
  (b* (((list ua uc ud um ra tc rp f u v x y z ep pc cc) l))
    (and (unsigned-byte-p 3 ua) (unsigned-byte-p 3 uc)
         (unsigned-byte-p 3 ud) (unsigned-byte-p 2 um)
         (unsigned-byte-p 6 ra) (<= ra 32)
         (unsigned-byte-p 3 tc) (<= tc 4)
         (unsigned-byte-p 3 rp) (unsigned-byte-p 3 f) (<= f 4)
         (unsigned-byte-p 1 u) (unsigned-byte-p 1 v)
         (unsigned-byte-p 1 x) (unsigned-byte-p 1 y) (unsigned-byte-p 1 z)
         (<= (+ u v) f)
         (unsigned-byte-p 1 ep) (unsigned-byte-p 1 pc) (unsigned-byte-p 1 cc)
         (implies (equal pc 1) (equal tc 0))
         (or (equal ua 0) (equal ua 1) (equal ua 3) (equal ua 7))
         (equal uc ud) (or (equal uc 0) (equal uc 1) (equal uc 3) (equal uc 7))
         (implies (< ua 4) (and (equal ra 0) (equal uc 0)))
         (implies (< uc 4) (and (equal tc 0) (equal ep 0) (equal pc 0) (equal cc 0)))
         (implies (or (< uc 4) (< ud 4))
                  (and (equal rp 0) (equal f 0)
                       (equal x 0) (equal y 0) (equal z 0))))))

(defund z641-good (l ev)
  (b* (((list ua uc ud & ra tc & f u v & & & & pc &) l)
       ((list & & issue ret adm take push pop clr ben) ev))
    (and (implies (or (equal ret 1) (equal issue 1)) (equal ben 1))
         (<= ret ra) (<= (+ ra issue) (+ 32 ret))
         (<= take tc) (<= (+ tc adm) (+ 4 take))
         (<= pop (- f (+ u v))) (<= (+ f push) (+ 4 pop))
         (implies (< ua 4) (and (equal issue 0) (equal ret 0)))
         (implies (< uc 4) (and (equal adm 0) (equal take 0) (equal clr 0)))
         (implies (or (< uc 4) (< ud 4)) (and (equal push 0) (equal pop 0)))
         (implies (equal pc 1) (and (equal clr 0) (equal adm 0)))
         (implies (equal clr 1) (and (equal tc 0) (equal adm 0))))))

(defund z641-zero () (list 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))

(defund z641-add (l ev)
  (b* (((list ua uc ud um ra tc rp f u & x y & ep pc &) l)
       ((list lockcore rootbad issue ret adm take push pop clr &) ev))
    (list (loghead 3 (1+ (* 2 ua))) (if (< ua 4) 0 (loghead 3 (1+ (* 2 uc))))
          (if (< ua 4) 0 (loghead 3 (1+ (* 2 ud))))
          (if (and (equal lockcore 1) (equal rootbad 0)) (loghead 2 (1+ (* 2 um))) 0)
          (- (+ ra issue) ret) (- (+ tc adm) take)
          (loghead 3 (+ rp pop)) (- (+ f push) pop)
          push u pop x y (logxor ep clr) clr pc)))

(defund z641-counts (l q)
  (b* (((list ua uc ud um ra tc rp f u v x y z ep pc cc) l)
       ((list arun crun drun mrun bhead btail bcount bnon bspace outstanding
              dep seen pending drain wb wg wf rb rg rsone rstwo wsone wstwo mv) q)
       (w (loghead 3 (+ rp f))))
    (and (equal arun ua) (equal crun uc) (equal drun ud) (equal mrun um)
         (equal bcount ra) (equal btail (loghead 5 (+ (4vec->lower bhead) ra)))
         (equal bnon (d491-b (< 0 ra))) (equal bspace (d491-b (< ra 32)))
         (equal outstanding tc) (equal dep ep) (equal pending pc) (equal seen pc)
         (equal drain cc)
         (equal rb rp) (equal wb w) (equal rg (d491-gray rp)) (equal wg (d491-gray w))
         (equal rsone (d491-gray (loghead 3 (- rp x))))
         (equal rstwo (d491-gray (loghead 3 (- rp (+ x y)))))
         (equal wsone (d491-gray (loghead 3 (- w u))))
         (equal wstwo (d491-gray (loghead 3 (- w (+ u v)))))
         (implies (equal (+ f x y z) 0) (equal wf 0))
         (implies (equal f (+ u v)) (equal mv 0)))))

(encapsulate nil
(local (defthm z641-integer-4vec
  (implies (integerp x) (equal (4vec x x) x))
  :hints (("Goal" :in-theory (enable 4vec)))))
(local (fgl::add-fgl-rewrite z641-integer-4vec))
(local (defthm z641-upper-4vec
  (implies (and (integerp x) (integerp y))
           (equal (4vec->upper (4vec x y)) x))
  :hints (("Goal" :in-theory (enable 4vec 4vec->upper)))))
(local (fgl::add-fgl-rewrite z641-upper-4vec))
(local (defthm z641-lower-4vec
  (implies (and (integerp x) (integerp y))
           (equal (4vec->lower (4vec x y)) y))
  :hints (("Goal" :in-theory (enable 4vec 4vec->lower)))))
(local (fgl::add-fgl-rewrite z641-lower-4vec))
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(def-svtv-data-export z641-count-data)
(make-event
 '(def-svtv-refinement z641-count-edge z641-count-data
    :svtv-spec z641-count-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
(make-event
 '(def-svtv-generalized-thm z641-count-reset-law
    :svtv z641-count-edge :svtv-spec z641-count-spec
    :input-vars (rst rst-after)
    :spec-override-vars ()
    :override-vars ()
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (new-arun new-crun new-drun new-mrun new-bhead
             new-btail new-bcount new-bnon new-bspace new-outstanding
             new-dep new-seen new-pending new-drain new-wb
             new-wg new-wf new-rb new-rg new-rsone
             new-rstwo new-wsone new-wstwo new-mv)
    :hyp (and (equal rst 0) (equal rst-after 1)
              )
    :concl (and (z641-range (z641-zero))
                (z641-counts (z641-zero) (list new-arun new-crun new-drun new-mrun new-bhead
             new-btail new-bcount new-bnon new-bspace new-outstanding
             new-dep new-seen new-pending new-drain new-wb
             new-wg new-wf new-rb new-rg new-rsone
             new-rstwo new-wsone new-wstwo new-mv)))))
(make-event
 '(def-svtv-to-fsm-thm z641-count-reset-physical
    :svtv-spec-thmname z641-count-reset-law :eliminate-override-vars :all :rule-classes nil))
(make-event
 '(def-svtv-generalized-thm z641-count-law
    :svtv z641-count-edge :svtv-spec z641-count-spec
    :input-vars (rst rst-after)
    :spec-override-vars ()
    :override-vars (arun crun drun mrun bhead
             btail bcount bnon bspace outstanding
             dep seen pending drain wb
             wg wf rb rg rsone
             rstwo wsone wstwo mv lockcore
             rootbad issue ret adm take
             push pop clr ben)
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (new-arun new-crun new-drun new-mrun new-bhead
             new-btail new-bcount new-bnon new-bspace new-outstanding
             new-dep new-seen new-pending new-drain new-wb
             new-wg new-wf new-rb new-rg new-rsone
             new-rstwo new-wsone new-wstwo new-mv)
    :hyp (and (equal rst 1) (equal rst-after 1)
              (implies (equal pop 1) (equal mv 1))
              (z641-range (list ua uc ud um ra tc rp f u v x y z ep pc cc))
              (z641-good (list ua uc ud um ra tc rp f u v x y z ep pc cc) (list lockcore rootbad issue ret adm
             take push pop clr ben))
              (z641-counts (list ua uc ud um ra tc rp f u v x y z ep pc cc) (list arun crun drun mrun bhead
             btail bcount bnon bspace outstanding
             dep seen pending drain wb
             wg wf rb rg rsone
             rstwo wsone wstwo mv)))
    :concl (and (z641-range (z641-add (list ua uc ud um ra tc rp f u v x y z ep pc cc) (list lockcore rootbad issue ret adm
             take push pop clr ben)))
                (z641-counts (z641-add (list ua uc ud um ra tc rp f u v x y z ep pc cc) (list lockcore rootbad issue ret adm
             take push pop clr ben)) (list new-arun new-crun new-drun new-mrun new-bhead
             new-btail new-bcount new-bnon new-bspace new-outstanding
             new-dep new-seen new-pending new-drain new-wb
             new-wg new-wf new-rb new-rg new-rsone
             new-rstwo new-wsone new-wstwo new-mv)))))
(make-event
 '(def-svtv-to-fsm-thm z641-count-physical
    :svtv-spec-thmname z641-count-law :eliminate-override-vars :all :rule-classes nil))
)

(make-event
 (b* ((svtv-data (svtv-data-set-design *g50-board-design* svtv-data))
      ((mv err svtv-data) (svtv-data-maybe-compute-flatten svtv-data))
      ((when err) (mv err nil state svtv-data))
      ((mv err names) (svtv-data-namemap->lhsmap
         '((ret . "u_machine.u_shared.u_backend.returning")
           (ben . "u_machine.u_shared.u_backend.enabled")) svtv-data)))
   (mv err (list 'defconst '*z641-count-probes* (list 'quote names)) state svtv-data)))

(defund z641-count-pin (key phase outs)
  (lhs-eval-zx (cdr (hons-get key *z641-count-probes*)) (nth phase outs)))

(defund z641-count-clock (phase envs outs)
  (and (natp phase) (<= (+ phase 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval
         (z641-count-edge-fsm-constraints) (nthcdr phase envs) (nthcdr phase outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr phase envs)) '(nil nil nil))))

(defund z641-count-state (phase outs)
  (list (d491-pin 'arun phase outs)
        (d491-pin 'crun phase outs)
        (d491-pin 'drun phase outs)
        (d491-pin 'mrun phase outs)
        (d491-pin 'bhead phase outs)
        (d491-pin 'btail phase outs)
        (d491-pin 'bcount phase outs)
        (d491-pin 'bnon phase outs)
        (d491-pin 'bspace phase outs)
        (d491-pin 'outstanding phase outs)
        (d491-pin 'dep phase outs)
        (d491-pin 'seen phase outs)
        (d491-pin 'pending phase outs)
        (d491-pin 'drain phase outs)
        (d491-pin 'wb phase outs)
        (d491-pin 'wg phase outs)
        (d491-pin 'wf phase outs)
        (d491-pin 'rb phase outs)
        (d491-pin 'rg phase outs)
        (d491-pin 'rsone phase outs)
        (d491-pin 'rstwo phase outs)
        (d491-pin 'wsone phase outs)
        (d491-pin 'wstwo phase outs)
        (d491-pin 'mv phase outs)))

(defund z641-count-events (phase outs)
  (list (d491-pin 'lockcore phase outs)
        (d491-pin 'rootbad phase outs)
        (d491-pin 'issue phase outs)
        (z641-count-pin 'ret phase outs)
        (d491-pin 'adm phase outs)
        (d491-pin 'take phase outs)
        (d491-pin 'push phase outs)
        (d491-pin 'pop phase outs)
        (d491-pin 'clr phase outs)
        (z641-count-pin 'ben phase outs)))

(defund z641-count-digital (phase outs)
  (and (unsigned-byte-p 3 (d491-pin 'arun phase outs))
       (unsigned-byte-p 3 (d491-pin 'crun phase outs))
       (unsigned-byte-p 3 (d491-pin 'drun phase outs))
       (unsigned-byte-p 2 (d491-pin 'mrun phase outs))
       (unsigned-byte-p 5 (d491-pin 'bhead phase outs))
       (unsigned-byte-p 5 (d491-pin 'btail phase outs))
       (unsigned-byte-p 6 (d491-pin 'bcount phase outs))
       (unsigned-byte-p 1 (d491-pin 'bnon phase outs))
       (unsigned-byte-p 1 (d491-pin 'bspace phase outs))
       (unsigned-byte-p 3 (d491-pin 'outstanding phase outs))
       (unsigned-byte-p 1 (d491-pin 'dep phase outs))
       (unsigned-byte-p 1 (d491-pin 'seen phase outs))
       (unsigned-byte-p 1 (d491-pin 'pending phase outs))
       (unsigned-byte-p 1 (d491-pin 'drain phase outs))
       (unsigned-byte-p 3 (d491-pin 'wb phase outs))
       (unsigned-byte-p 3 (d491-pin 'wg phase outs))
       (unsigned-byte-p 1 (d491-pin 'wf phase outs))
       (unsigned-byte-p 3 (d491-pin 'rb phase outs))
       (unsigned-byte-p 3 (d491-pin 'rg phase outs))
       (unsigned-byte-p 3 (d491-pin 'rsone phase outs))
       (unsigned-byte-p 3 (d491-pin 'rstwo phase outs))
       (unsigned-byte-p 3 (d491-pin 'wsone phase outs))
       (unsigned-byte-p 3 (d491-pin 'wstwo phase outs))
       (unsigned-byte-p 1 (d491-pin 'mv phase outs))
       (unsigned-byte-p 1 (d491-pin 'lockcore phase outs))
       (unsigned-byte-p 1 (d491-pin 'rootbad phase outs))
       (unsigned-byte-p 1 (d491-pin 'issue phase outs))
       (unsigned-byte-p 1 (z641-count-pin 'ret phase outs))
       (unsigned-byte-p 1 (d491-pin 'adm phase outs))
       (unsigned-byte-p 1 (d491-pin 'take phase outs))
       (unsigned-byte-p 1 (d491-pin 'push phase outs))
       (unsigned-byte-p 1 (d491-pin 'pop phase outs))
       (unsigned-byte-p 1 (d491-pin 'clr phase outs))
       (unsigned-byte-p 1 (z641-count-pin 'ben phase outs))))

(in-theory (disable fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                    z641-count-edge-fsm-constraints svex-envlists-ovtestsimilar
                    lhprobe-constraintlist-overridemux-eval unsigned-byte-p))

(defund z641-operating (phase envs outs)
  (and (z641-count-clock phase envs outs)
       (z641-count-digital phase outs)
       (equal (d491-pin 'rst phase envs) 1)
       (equal (d491-pin 'rst (+ 2 phase) envs) 1)
       (implies (equal (d491-pin 'pop phase outs) 1)
                (equal (d491-pin 'mv phase outs) 1))))

(defund z641-start (phase envs outs)
  (and (z641-count-clock phase envs outs)
       (equal (d491-pin 'rst phase envs) 0)
       (equal (d491-pin 'rst (+ 2 phase) envs) 1)))

(defthm z641-reset-counts
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (z641-start phase envs outs)
             (and (z641-range (z641-zero))
                  (z641-counts (z641-zero) (z641-count-state (+ 2 phase) outs)))))
  :hints (("Goal"
           :use ((:instance z641-count-reset-physical (base-cycle phase) (base-cycle+2 (+ 2 phase))))
           :in-theory (enable z641-count-clock z641-start z641-count-state d491-pin)))
  :rule-classes nil)

(local (defthm z641-update-counts
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (ev (z641-count-events phase outs))
         (l (list ua uc ud um ra tc rp f u v x y z ep pc cc)))
    (implies (and (z641-operating phase envs outs) (z641-range l)
                  (z641-good l ev)
                  (z641-counts l (z641-count-state phase outs)))
             (and (z641-range (z641-add l ev))
                  (z641-counts (z641-add l ev) (z641-count-state (+ 2 phase) outs)))))
  :hints (("Goal"
           :use ((:instance z641-count-physical (base-cycle phase) (base-cycle+2 (+ 2 phase))))
           :in-theory (enable z641-count-clock z641-operating z641-count-digital
                              z641-count-pin d491-pin z641-count-state z641-count-events)
           :do-not '(preprocess) :do-not-induct t))
  :rule-classes nil))

(defund z641-shaped (l)
  (equal l (list (nth 0 l) (nth 1 l) (nth 2 l) (nth 3 l) (nth 4 l) (nth 5 l) (nth 6 l) (nth 7 l) (nth 8 l) (nth 9 l) (nth 10 l) (nth 11 l) (nth 12 l) (nth 13 l) (nth 14 l) (nth 15 l))))

(local (defthm z641-shape-list
  (z641-shaped (list ua uc ud um ra tc rp f u v x y z ep pc cc))
  :hints (("Goal" :in-theory (enable z641-shaped nth)))))

(defthm z641-shape-add
  (and (z641-shaped (z641-zero)) (z641-shaped (z641-add l ev)))
  :hints (("Goal" :in-theory (e/d (z641-zero z641-add) (loghead floor)))))

(defthm z641-count-step
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (ev (z641-count-events phase outs)))
    (implies (and (z641-operating phase envs outs)
                  (z641-shaped l) (z641-range l) (z641-good l ev)
                  (z641-counts l (z641-count-state phase outs)))
             (and (z641-shaped (z641-add l ev))
                  (z641-range (z641-add l ev))
                  (z641-counts (z641-add l ev) (z641-count-state (+ 2 phase) outs)))))
  :hints (("Goal" :use (z641-shaped (:instance z641-update-counts
                          (ua (nth 0 l))
                          (uc (nth 1 l))
                          (ud (nth 2 l))
                          (um (nth 3 l))
                          (ra (nth 4 l))
                          (tc (nth 5 l))
                          (rp (nth 6 l))
                          (f (nth 7 l))
                          (u (nth 8 l))
                          (v (nth 9 l))
                          (x (nth 10 l))
                          (y (nth 11 l))
                          (z (nth 12 l))
                          (ep (nth 13 l))
                          (pc (nth 14 l))
                          (cc (nth 15 l))))
                  :in-theory (disable z641-shaped)
                  :do-not-induct t))
  :rule-classes nil)


(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun z641-time (n) (+ 2 (* 2 n)))

; Process n ordinary board clocks after the sampled reset at phase 0.
; The ledger reads only clock-release controls and transfer events.
(defun z641-ledger (n outs)
  (if (zp n) (z641-zero)
    (z641-add (z641-ledger (1- n) outs)
              (z641-count-events (z641-time (1- n)) outs))))

(defun z641-traffic (n envs outs)
  (if (zp n) (z641-start 0 envs outs)
    (let ((k (z641-time (1- n))))
      (and (z641-traffic (1- n) envs outs)
           (z641-operating k envs outs)
           (z641-good (z641-ledger (1- n) outs) (z641-count-events k outs))))))

(defthm z641-balances-from-reset
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (l (z641-ledger n outs)))
    (implies (and (natp n) (z641-traffic n envs outs))
             (and (z641-shaped l) (z641-range l)
                  (z641-counts l (z641-count-state (z641-time n) outs)))))
  :hints (("Goal"
           :induct (z641-traffic n envs (fsm-eval envs initst (g50-candidate-board-fsm)))
           :do-not '(generalize fertilize))
          ("Subgoal *1/1" :use ((:instance z641-reset-counts (phase 0))))
          ("Subgoal *1/2"
           :use ((:instance z641-count-step
                  (phase (z641-time (1- n)))
                  (l (z641-ledger (1- n)
                                  (fsm-eval envs initst (g50-candidate-board-fsm))))))))
  :rule-classes nil)


; The quiescence test uses just the ledger. It allows matching prior
; traffic, pointer wrap and earlier completed CLEAR pulses.
(defund z641-balanced (n ptr epoch outs)
  (equal (z641-ledger n outs)
         (list 7 7 7 3 0 0 ptr 0 0 0 0 0 0 epoch 0 0)))
