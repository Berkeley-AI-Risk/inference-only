; The final lane visits PC 102 ages 2 through 7 and PC 103 ages 0 through 7.
; Only a live scheduled edge can enter a noninitial point of that window.
(in-package "SV")

(include-book "native-terminal-effects" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-aligned-running-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-service-owner-exclusive" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (acl2::set-slow-alist-action nil))

(defund s14-terminal-window-rank (view)
  (let ((pc (nth 2 view)) (age (nth 3 view)))
    (and (equal view (list 1 0 pc age 511 0 0 (nth 7 view) (nth 8 view) (nth 9 view)))
         (natp age) (< age 8)
         (cond ((equal pc 103) (+ 6 age))
               ((and (equal pc 102) (<= 2 age)) (- age 2))
               (t nil)))))

(defund s14-terminal-window-pc (rank)
  (if (< rank 6) 102 103))

(defund s14-terminal-window-age (rank)
  (if (< rank 6) (+ 2 rank) (- rank 6)))

(defthmd s14-terminal-window-rank-identifies-the-exact-cursor
  (implies (equal (s14-terminal-window-rank view) rank)
    (iff (natp rank)
         (and (natp rank) (<= rank 13)
              (equal view (list 1 0 (s14-terminal-window-pc rank)
                                       (s14-terminal-window-age rank)
                                       511 0 0 (nth 7 view) (nth 8 view) (nth 9 view))))))
  :hints (("Goal" :in-theory (enable s14-terminal-window-rank
                                    s14-terminal-window-pc s14-terminal-window-age)
                   :do-not-induct t)))

(defthmd s14-terminal-clock-has-window-rank-thirteen
  (implies (s14-aligned-terminal-service-clockp rom prior phase ref rx)
    (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) 13))
  :hints (("Goal"
    :use s14-aligned-terminal-clock-samples-the-original-pc103-transaction
    :in-theory (union-theories '(s14-terminal-window-rank nth car-cons cdr-cons
          (:e natp) (:e <) (:e equal) (:e binary-+) (:e zp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-pc102-slot-has-eight-clocks
   (equal (acl2::m5d-pc-slot 102 ell pos) 8)
   :hints (("Goal" :in-theory (enable acl2::m5d-pc-slot acl2::m5d-source-block
                 acl2::m5d-local-blocks acl2::m5d-region-blocks acl2::m5d-source-region
                 acl2::tp-head acl2::tp-block acl2::tp-rms acl2::tp-slot)
            :do-not-induct t))))

(local
 (defthm s14-pc102-leaves-its-age-counter-at-seven
   (implies (and (equal pc 102)
                 (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                 (not (equal (acl2::m5d-pc-class pc age i j k ell pos) :age)))
     (equal age 7))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-pc-class
                       s14-pc102-slot-has-eight-clocks)
                    (acl2::m5d-pc-slot acl2::m5d-pc-dim acl2::m5d-within-block
                     acl2::m5d-body-width acl2::m5d-hardware-coordinate-p))
     :do-not-induct t))))

(local
 (defthmd s14-no-block-restart-enters-pc103
   (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
     (not (equal (acl2::m5d-first-pc pc) 103)))
   :hints (("Goal"
     :use ((:instance acl2::m5d-go-back-to-first-pc-of-current-block
              (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
     :in-theory (union-theories '(acl2::m5d-live-coordinate-p (:e acl2::m5d-within-block)
                                  (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-window-rank-inverts-the-original-cursor-clock
  (let* ((next (acl2::m5d-pc-target pc age i j k ell pos limit))
         (rank (s14-terminal-window-rank next)))
    (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (posp rank))
      (equal (s14-terminal-window-rank (list 1 0 pc age i j k ell pos limit))
             (1- rank))))
  :hints (("Goal"
    :use (s14-no-block-restart-enters-pc103 s14-pc102-leaves-its-age-counter-at-seven)
    :in-theory (e/d (s14-terminal-window-rank acl2::m5d-pc-target acl2::m5d-next-block-site
                     acl2::m5d-live-coordinate-p)
                    (acl2::m5d-pc-class acl2::m5d-first-pc acl2::m5d-pc-slot acl2::m5d-pc-dim
                     acl2::m5d-hardware-coordinate-p))
    :do-not-induct t)))

(local
 (defthmd s14-final-window-ranked-cursors-are-busy
   (implies (natp (s14-terminal-window-rank view))
     (equal (car view) 1))
   :hints (("Goal" :in-theory (enable s14-terminal-window-rank)
                    :do-not-induct t))))

(local
 (defthmd s14-launch-enters-the-program-before-the-final-window
   (let ((next (s14-public-native-high prior (car pins) (cadr pins))))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (bitp (cadr pins))
                   (equal (acl2::m5ds-phase pins ref) :launch))
       (not (s14-terminal-window-rank (m5d-vg-cursor-view next)))))
   :hints (("Goal"
     :use (m5ds-m1-step-loads-all-ten-actual-cursor-fields-without-any-arithmetic-status-precondition
           s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
           m5ds-five-raw-register-views-are-the-five-original-public-service-fields
           (:instance acl2::m5ds-phase-launch-or-append-is-idle
             (acl2::s ref) (acl2::pins pins)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          s14-effect-old-service-fields-agree m5ds-old-public-owner-agreement
          s14-terminal-window-rank member-equal nth car-cons cdr-cons
          (:e member-eq) (:e member-equal) (:e car) (:e cdr) (:e equal) (:e zp) (:e binary-+))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-parked-original-clock-without-launch-leaves-no-plan
   (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                 (not (equal (acl2::m5ds-phase pins ref) :run))
                 (not (equal (acl2::m5ds-phase pins ref) :launch)))
     (not (acl2::tp-get :plan (acl2::m5ds-next pins edge rom ref))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
             (acl2::s ref) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
           (:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref)))
     :in-theory (union-theories '(acl2::m5ds-phase member-equal (:e member-eq) (:e member-equal)
                   car-cons cdr-cons (:e equal) (:e car) (:e cdr))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-a-ranked-successor-cannot-follow-reset-clear-or-launch
  (let* ((next (s14-public-native-high prior (car pins) (cadr pins)))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-fitted-old-busy-and-length-match next next-ref)
                  (bitp (cadr pins))
                  (natp (s14-terminal-window-rank (m5d-vg-cursor-view next))))
      (equal (acl2::m5ds-phase pins ref) :run)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :launch))
    :use (s14-launch-enters-the-program-before-the-final-window
          s14-parked-original-clock-without-launch-leaves-no-plan
          (:instance s14-final-window-ranked-cursors-are-busy
            (view (m5d-vg-cursor-view (s14-public-native-high prior (car pins) (cadr pins)))))
          (:instance s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register
            (prior (s14-public-native-high prior (car pins) (cadr pins)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          s14-routed-uart-agrees s14-fitted-old-busy-and-length-match (:e equal) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-running-window-clock-uses-the-aligned-fitted-cursor
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
         (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (bitp rx) (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior)))
      (and (equal (car pins) 1)
           (acl2::m5d-engine-valid rom ref)
           (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor view))
           (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
           (equal (m5d-vg-cursor-view (s14-public-native-high prior 1 rx))
                  (acl2::m5d-pc-target pc age i j k ell pos limit)))))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-aligned-original-running-clock-has-released-physical-permit
          (:instance m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
            (rx (cadr pins)) (pc (nth 2 (m5d-vg-cursor-view prior)))
            (age (nth 3 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
            (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant m5d-active-state-p m5d-canonical-running
          m5d-vg-uncancelled s14-public-native-pre s14-native-observed-rise
          s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-window-sampled-field-is-its-svex-term
   (implies (and (natp index) (< index (len terms)))
     (equal (nth index (svexlist-eval terms env))
            (svex-eval (nth index terms) env)))
   :hints (("Goal" :induct (nth index terms)
            :in-theory (enable svexlist-eval nth)))))

(local
 (defund s14-window-board-command-terms ()
   (let ((terms (s14-snapshot-field-equations)))
     (list (nth 11 terms) (nth 12 terms) (nth 9 terms)
           (nth 10 terms) (nth 7 terms)))))

(local
 (defund s14-window-expected-command-terms ()
   (let ((terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
     (list (nth 2 terms) (nth 3 terms) (nth 0 terms) (nth 1 terms)
           (s14-public-limit-term 1 (svex-var "service_rst_n"))))))

(local
 (defthmd s14-window-fitted-and-cursor-command-terms-rewrite-to-the-same-expressions
   (equal (svexlist-rewrite-top (s14-window-board-command-terms))
          (svexlist-rewrite-top (s14-window-expected-command-terms)))
   :hints (("Goal"
     :in-theory (union-theories '((:e s14-window-board-command-terms)
          (:e s14-window-expected-command-terms) (:e svexlist-rewrite-top-fn))
       (theory 'minimal-theory))))))

(local
 (defthmd s14-window-command-bits-use-the-prior-delay-and-reset-terms
   (let ((p (s14-snapshot-board-fields env)))
     (equal (list (nth 11 p) (nth 12 p) (nth 9 p) (nth 10 p) (nth 7 p))
            (svexlist-eval (s14-window-expected-command-terms) env)))
   :hints (("Goal"
     :use (s14-window-fitted-and-cursor-command-terms-rewrite-to-the-same-expressions
           (:instance svexlist-rewrite-top-correct (x (s14-window-board-command-terms)) (verbosep nil))
           (:instance svexlist-rewrite-top-correct (x (s14-window-expected-command-terms)) (verbosep nil)))
     :in-theory (union-theories '(s14-snapshot-board-fields svexlist-eval
          s14-window-sampled-field-is-its-svex-term (:e s14-window-board-command-terms)
          (:e s14-snapshot-field-equations) (:e nth) (:e len) (:e natp) (:e <)
          car-cons cdr-cons (:e endp))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-window-old-command-terms-read-the-cursor-fields
   (let ((v (m5d-vg-cursor-view env)))
     (equal (svexlist-eval (s14-window-expected-command-terms) env)
            (list (nth 2 v) (nth 3 v) (nth 0 v) (nth 1 v)
                  (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env))))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields svexlist-eval
          (:e s14-window-expected-command-terms) (:e s14-public-previous-term)
          (:e s14-public-limit-term) (:e svex-var) nth (:e nth) (:e zp) (:e endp) (:e binary-+) (:e car) (:e cdr)
          car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-window-released-reset-pin-evaluates-to-one-in-the-base
   (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                     (s14-public-base-env 1 rx params prior))
          1)
   :hints (("Goal"
     :in-theory (enable s14-public-limit-term s14-public-base-env svex-eval
                        svexlist-eval svex-apply svex-env-lookup)
     :do-not-induct t))))

(local
 (defthmd s14-window-cons-equality
   (equal (equal (cons a b) (cons c d))
          (and (equal a c) (equal b d)))))

(local
 (defthmd s14-window-released-command-fields-follow-the-physical-state
   (let ((view (m5d-vg-cursor-view prior)))
     (equal (s14-winner-native-command-fields prior 1 rx)
            (list (nth 2 view) (nth 3 view) (nth 0 view) (nth 1 view) 1
                  (svex-env-lookup "chip/service/n216_7" (s14-public-native-pre prior 1 rx)))))
   :hints (("Goal"
     :use ((:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
           (:instance s14-window-command-bits-use-the-prior-delay-and-reset-terms
              (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-winner-native-command-fields s14-public-native-base
          s14-window-old-command-terms-read-the-cursor-fields
          s14-window-released-reset-pin-evaluates-to-one-in-the-base
          s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
          m5d-vg-view-reads-the-actual-prior-registers mv-nth (:e mv-nth) (:e zp)
          car-cons cdr-cons s14-window-cons-equality (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-ranked-running-clock-samples-the-fitted-winner-controls
  (let ((rank (s14-terminal-window-rank (m5d-vg-cursor-view prior))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (bitp (cadr pins)) (natp rank))
      (and (s14-winner-known-pins pins)
           (s14-winner-live-at (s14-winner-native-command-fields prior (car pins) (cadr pins))
                               (s14-terminal-window-pc rank) (s14-terminal-window-age rank)))))
  :hints (("Goal"
    :use ((:instance s14-terminal-window-rank-identifies-the-exact-cursor
            (view (m5d-vg-cursor-view prior))
            (rank (s14-terminal-window-rank (m5d-vg-cursor-view prior))))
          s14-aligned-original-running-clock-has-released-physical-permit
          (:instance s14-window-released-command-fields-follow-the-physical-state (rx (cadr pins)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::s ref) (acl2::pins pins)))
    :in-theory (union-theories '(s14-winner-live-at s14-winner-known-pins nth
         (:e natp) (:e bitp) (:e equal) (:e zp) (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
