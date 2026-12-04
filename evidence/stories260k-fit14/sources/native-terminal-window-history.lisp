; Track the actual issue clock and sampled input suffix through the literal
; fitted and reference service transitions.
(in-package "SV")

(include-book "native-terminal-window-cursor" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (include-book "std/lists/take" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (include-book "std/lists/nthcdr" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(local (in-theory (disable s14-public-native-high s14-routed-uart-phase-next acl2::m5ds-next)))

(defund s14-terminal-window-clock-p (rank pins rom prior ref)
  (and (natp rank) (< rank 13)
       (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) rank)
       (s14-winner-known-pins pins)
       (s14-winner-live-at (s14-winner-native-command-fields prior (car pins) (cadr pins))
          (s14-terminal-window-pc rank) (s14-terminal-window-age rank))
       (acl2::m5d-engine-valid rom ref)
       (equal (acl2::m5d-reference-cursor ref)
              (acl2::m5d-logical-cursor (m5d-vg-cursor-view prior)))
       (equal (acl2::m5ds-phase pins ref) :run)))

; All reference cycles in this suffix are :run. Their next state is
; independent of the edge argument used for public commands.
(defthm s14-terminal-running-reference-step-is-edge-independent
  (implies (equal (acl2::m5ds-phase pins ref) :run)
    (equal (acl2::m5ds-next pins edge rom ref)
           (acl2::m5ds-next pins other rom ref)))
  :rule-classes nil
  :hints (("Goal"
    :use ((:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
             (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
             (acl2::pins pins) (acl2::s ref) (acl2::edge other) (acl2::rom rom)))
    :in-theory (theory 'minimal-theory))))

(defun s14-terminal-window-prefix-p (rank samples edge rom prior ref)
  (declare (xargs :measure (acl2-count samples)))
  (if (endp samples) t
    (let ((pins (car samples)))
      (and (s14-terminal-window-clock-p rank pins rom prior ref)
           (s14-terminal-window-prefix-p (1+ rank) (cdr samples) edge rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(local
 (defthmd s14-terminal-fitted-window-drive-appends
   (implies (true-listp a)
     (equal (s14-winner-drive prior (append a b))
            (s14-winner-drive (s14-winner-drive prior a) b)))
   :hints (("Goal" :induct (s14-winner-drive prior a)
     :in-theory (union-theories '(s14-winner-drive binary-append true-listp
                                  endp car-cons cdr-cons)
                                (theory 'minimal-theory))))))

(local
 (defthmd s14-terminal-reference-window-drive-appends
   (implies (true-listp a)
     (equal (s14-terminal-original-run (append a b) edge rom ref)
            (s14-terminal-original-run b edge rom
              (s14-terminal-original-run a edge rom ref))))
   :hints (("Goal" :induct (s14-terminal-original-run a edge rom ref)
     :in-theory (union-theories '(s14-terminal-original-run binary-append true-listp
                                  endp car-cons cdr-cons)
                                (theory 'minimal-theory))))))

(local
 (defthmd s14-terminal-fitted-and-reference-window-drives-append
   (implies (true-listp a)
     (and (equal (s14-winner-drive prior (append a b))
                 (s14-winner-drive (s14-winner-drive prior a) b))
          (equal (s14-terminal-original-run (append a b) edge rom ref)
                 (s14-terminal-original-run b edge rom
                   (s14-terminal-original-run a edge rom ref)))))
   :hints (("Goal"
     :use (s14-terminal-fitted-window-drive-appends
           s14-terminal-reference-window-drive-appends)
     :in-theory (theory 'minimal-theory)))))

(local
 (defthmd s14-terminal-window-prefix-splits-at-an-exact-appended-suffix
   (implies (and (natp rank) (true-listp a))
     (equal (s14-terminal-window-prefix-p rank (append a b) edge rom prior ref)
            (and (s14-terminal-window-prefix-p rank a edge rom prior ref)
                 (s14-terminal-window-prefix-p (+ rank (len a)) b edge rom
                   (s14-winner-drive prior a)
                   (s14-terminal-original-run a edge rom ref)))))
   :hints (("Goal"
     :induct (s14-terminal-window-prefix-p rank a edge rom prior ref)
     :in-theory (enable s14-terminal-window-prefix-p s14-winner-drive s14-terminal-original-run)
     :do-not '(generalize)))))

; The witness contains the fitted issue state, reference issue state,
; actual issue edge number, and all sampled pins up to the current state.
(defund s14-terminal-window-witness-p (rank witness rom prior ref)
  (or (not (posp rank))
      (b* (((list initial issue-ref edge samples) witness))
        (and (true-listp samples) (equal (len samples) rank)
             (equal (s14-terminal-window-rank (m5d-vg-cursor-view initial)) 0)
             (equal (acl2::m5d-reference-cursor issue-ref)
                    (acl2::m5d-logical-cursor (m5d-vg-cursor-view initial)))
             (s14-final-winner-issue-operands-match initial (car samples) rom issue-ref)
             (s14-terminal-window-prefix-p 0 samples edge rom initial issue-ref)
             (equal prior (s14-winner-drive initial samples))
             (equal ref (s14-terminal-original-run samples edge rom issue-ref))))))

(defund s14-terminal-window-witness-next (pins edge prior ref witness)
  (let ((rank (s14-terminal-window-rank (m5d-vg-cursor-view prior))))
    (and (equal (acl2::m5ds-phase pins ref) :run)
         (cond ((equal rank 0) (list prior ref edge (list pins)))
               ((and (posp rank) (< rank 13))
                (list (car witness) (cadr witness) (caddr witness)
                      (append (cadddr witness) (list pins))))
               (t nil)))))

; Alignment and successor ownership are supplied by the service invariant.
; Running cursor health is used only on edges entering positive window ranks.
(defund s14-terminal-history-clock-inputs-p (pins edge rom prior phase ref)
  (let* ((rst (car pins)) (rx (cadr pins))
         (next (s14-public-native-high prior rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref))
         (rank (s14-terminal-window-rank (m5d-vg-cursor-view prior)))
         (next-rank (s14-terminal-window-rank (m5d-vg-cursor-view next))))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (s14-joint-public-and-storage-alignment rom prior phase ref)
         (s14-fitted-old-busy-and-length-match next next-ref)
         (implies (and (equal (acl2::m5ds-phase pins ref) :run) (posp next-rank))
           (and (m5d-vg-healthy-contacts prior rx)
                (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                (implies (equal rank 0)
                  (s14-final-winner-issue-operands-match prior pins rom ref)))))))

(local
 (defthmd s14-positive-window-rank-has-a-preterminal-predecessor
   (implies (and (posp rank) (<= rank 13))
     (and (natp (1- rank)) (< (1- rank) 13)))))

(local
 (defthmd s14-running-window-view-has-the-canonical-cursor-shape
   (let ((view (m5d-vg-cursor-view prior)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run))
       (equal view (list 1 0 (nth 2 view) (nth 3 view) (nth 4 view)
                         (nth 5 view) (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view)))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy
              (acl2::s ref) (acl2::pins pins)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant m5d-active-state-p
          m5d-canonical-running)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-window-rank-is-at-most-thirteen
   (implies (natp (s14-terminal-window-rank view))
     (<= (s14-terminal-window-rank view) 13))
   :hints (("Goal" :in-theory (enable s14-terminal-window-rank) :do-not-induct t))))

(local
 (defthmd s14-positive-next-rank-supplies-the-live-predecessor-clock
   (let* ((next (s14-public-native-high prior (car pins) (cadr pins)))
          (rank (s14-terminal-window-rank (m5d-vg-cursor-view prior)))
          (next-rank (s14-terminal-window-rank (m5d-vg-cursor-view next)))
          (view (m5d-vg-cursor-view prior)))
     (implies (and (s14-terminal-history-clock-inputs-p pins edge rom prior phase ref)
                   (posp next-rank))
       (and (equal (acl2::m5ds-phase pins ref) :run)
            (equal rank (1- next-rank))
            (natp rank) (< rank 13)
            (s14-terminal-window-clock-p rank pins rom prior ref)
            (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor view))
            (implies (equal rank 0)
              (s14-final-winner-issue-operands-match prior pins rom ref)))))
   :hints (("Goal"
     :use (s14-a-ranked-successor-cannot-follow-reset-clear-or-launch
           s14-running-window-clock-uses-the-aligned-fitted-cursor
           s14-ranked-running-clock-samples-the-fitted-winner-controls
           s14-running-window-view-has-the-canonical-cursor-shape
           (:instance s14-positive-window-rank-has-a-preterminal-predecessor
             (rank (s14-terminal-window-rank
                      (m5d-vg-cursor-view (s14-public-native-high prior (car pins) (cadr pins))))))
           (:instance s14-window-rank-is-at-most-thirteen
             (view (m5d-vg-cursor-view (s14-public-native-high prior (car pins) (cadr pins)))))
           (:instance s14-window-rank-inverts-the-original-cursor-clock
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
             (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
             (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
     :in-theory (union-theories '(s14-terminal-history-clock-inputs-p s14-terminal-window-clock-p
                             posp natp (:e bitp) (:e equal) (:e <) (:e binary-+) acl2::fold-consts-in-+ car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-first-window-clock-creates-its-real-issue-witness
   (let ((next (s14-public-native-high prior (car pins) (cadr pins)))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
     (implies (and (s14-terminal-history-clock-inputs-p pins edge rom prior phase ref)
                   (equal (s14-terminal-window-rank (m5d-vg-cursor-view next)) 1))
       (s14-terminal-window-witness-p 1
         (s14-terminal-window-witness-next pins edge prior ref witness) rom next next-ref)))
   :hints (("Goal"
     :use s14-positive-next-rank-supplies-the-live-predecessor-clock
     :in-theory (union-theories '(s14-terminal-window-witness-p s14-terminal-window-witness-next
          s14-terminal-window-prefix-p s14-winner-drive s14-terminal-original-run true-listp
          (:e posp) (:e binary-+) (:e equal) (:e endp) len (:e len)
          (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-length-keeps-its-value-with-zero-added
   (equal (+ 0 (len x)) (len x))))

(local
 (defthmd s14-positive-rank-other-than-one-has-a-positive-predecessor
   (implies (and (posp rank) (not (equal rank 1)))
     (posp (1- rank)))))

(local
 (defthmd s14-subsequent-window-clock-appends-the-sampled-pins
   (let* ((next (s14-public-native-high prior (car pins) (cadr pins)))
          (next-ref (acl2::m5ds-next pins edge rom ref))
          (rank (s14-terminal-window-rank (m5d-vg-cursor-view prior)))
          (next-rank (s14-terminal-window-rank (m5d-vg-cursor-view next))))
     (implies (and (s14-terminal-history-clock-inputs-p pins edge rom prior phase ref)
                   (posp next-rank) (not (equal next-rank 1))
                   (s14-terminal-window-witness-p rank witness rom prior ref))
       (s14-terminal-window-witness-p next-rank
         (s14-terminal-window-witness-next pins edge prior ref witness) rom next next-ref)))
   :hints (("Goal"
     :use (s14-positive-next-rank-supplies-the-live-predecessor-clock
           (:instance s14-terminal-fitted-and-reference-window-drives-append
             (a (cadddr witness)) (b (list pins)) (prior (car witness))
             (ref (cadr witness)) (edge (caddr witness)))
           (:instance s14-terminal-window-prefix-splits-at-an-exact-appended-suffix
             (rank 0) (a (cadddr witness)) (b (list pins)) (prior (car witness))
             (ref (cadr witness)) (edge (caddr witness)))
           (:instance s14-terminal-running-reference-step-is-edge-independent (other (caddr witness)))
           (:instance s14-positive-rank-other-than-one-has-a-positive-predecessor
             (rank (s14-terminal-window-rank
                      (m5d-vg-cursor-view (s14-public-native-high prior (car pins) (cadr pins)))))))
     :in-theory (union-theories '(s14-terminal-window-witness-p s14-terminal-window-witness-next
           s14-terminal-window-prefix-p s14-winner-drive s14-terminal-original-run
           acl2::len-of-append acl2::true-listp-append acl2::car-of-append
           s14-length-keeps-its-value-with-zero-added true-listp
           posp natp len acl2::fold-consts-in-+ acl2::commutativity-of-+
           (:e endp) (:e binary-+) (:e equal) (:e len) (:e car) (:e cdr) (:e <) car-cons cdr-cons)
         (theory 'minimal-theory))
     :do-not '(generalize eliminate-destructors) :do-not-induct t))))

(defthmd s14-one-service-clock-extends-the-reached-terminal-window
  (let* ((next (s14-public-native-high prior (car pins) (cadr pins)))
         (next-ref (acl2::m5ds-next pins edge rom ref))
         (rank (s14-terminal-window-rank (m5d-vg-cursor-view prior)))
         (next-rank (s14-terminal-window-rank (m5d-vg-cursor-view next))))
    (implies (and (s14-terminal-history-clock-inputs-p pins edge rom prior phase ref)
                  (s14-terminal-window-witness-p rank witness rom prior ref))
      (s14-terminal-window-witness-p next-rank
         (s14-terminal-window-witness-next pins edge prior ref witness) rom next next-ref)))
  :hints (("Goal"
    :use (s14-first-window-clock-creates-its-real-issue-witness
          s14-subsequent-window-clock-appends-the-sampled-pins)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)
   ("Goal'"
    :in-theory (union-theories '(s14-terminal-window-witness-p (:e posp))
       (theory 'minimal-theory)))))

(defun s14-terminal-window-history (history edge rom prior phase ref witness)
  (declare (xargs :measure (acl2-count history)))
  (if (endp history) (list prior phase ref witness)
    (let ((pins (car history)))
      (s14-terminal-window-history (cdr history) (1+ edge) rom
        (s14-public-native-high prior (car pins) (cadr pins))
        (s14-routed-uart-phase-next prior phase (car pins) (cadr pins))
        (acl2::m5ds-next pins edge rom ref)
        (s14-terminal-window-witness-next pins edge prior ref witness)))))

(defun s14-terminal-window-history-inputs-p (history edge rom prior phase ref)
  (declare (xargs :measure (acl2-count history)))
  (if (endp history) t
    (let ((pins (car history)))
      (and (s14-terminal-history-clock-inputs-p pins edge rom prior phase ref)
           (s14-terminal-window-history-inputs-p (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (s14-routed-uart-phase-next prior phase (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-finite-service-history-retains-the-current-terminal-window
  (let ((out (s14-terminal-window-history history edge rom prior phase ref witness)))
    (implies (and (s14-terminal-window-history-inputs-p history edge rom prior phase ref)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                    witness rom prior ref))
      (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view (car out)))
        (cadddr out) rom (car out) (caddr out))))
  :hints (("Goal"
    :induct (s14-terminal-window-history history edge rom prior phase ref witness)
    :in-theory (union-theories '(s14-terminal-window-history s14-terminal-window-history-inputs-p
          s14-one-service-clock-extends-the-reached-terminal-window endp car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-physical-reset-clears-the-terminal-window-rank
  (implies (bitp rx)
    (not (s14-terminal-window-rank (m5d-vg-cursor-view (s14-public-native-high prior 0 rx)))))
  :hints (("Goal"
    :use (s14-physical-reset-establishes-the-original-busy-and-tape-length
          (:instance s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register
            (prior (s14-public-native-high prior 0 rx))))
    :in-theory (union-theories '(s14-fitted-old-busy-and-length-match s14-terminal-window-rank
          (:e acl2::tp-reset) (:e acl2::tp-get) (:e equal) (:e car) car-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-terminal-prefix-supplies-the-original-live-window
   (implies (and (s14-terminal-window-prefix-p rank samples edge rom prior ref)
                 (acl2::m5d-engine-valid rom (s14-terminal-original-run samples edge rom ref)))
     (s14-terminal-original-live-windowp samples edge rom ref))
   :hints (("Goal"
     :induct (s14-terminal-window-prefix-p rank samples edge rom prior ref)
     :in-theory (union-theories '(s14-terminal-window-prefix-p s14-terminal-window-clock-p
          s14-terminal-original-live-windowp s14-terminal-original-run endp car-cons cdr-cons)
       (theory 'minimal-theory))))))

(local
 (defthmd s14-four-middle-ranks-have-pc102-middle-ages
   (implies (and (natp rank) (<= 1 rank) (< rank 5))
     (member-equal (+ 2 rank) '(3 4 5 6)))
   :hints (("Goal" :cases ((equal rank 1) (equal rank 2) (equal rank 3))))))

(local
 (defthmd s14-terminal-prefix-supplies-pc102-middle-clocks
   (implies (and (natp rank) (<= 1 rank) (equal (+ rank (len samples)) 5)
                 (s14-terminal-window-prefix-p rank samples edge rom prior ref))
     (s14-winner-ordered-middle 102 (+ 2 rank) prior samples))
   :hints (("Goal"
     :induct (s14-terminal-window-prefix-p rank samples edge rom prior ref)
     :in-theory (e/d (s14-terminal-window-prefix-p s14-terminal-window-clock-p
                      s14-terminal-window-pc s14-terminal-window-age
                      s14-winner-ordered-middle s14-winner-live-at
                      s14-four-middle-ranks-have-pc102-middle-ages)
                    (s14-winner-native-command-fields m5d-vg-cursor-view
                     acl2::m5ds-phase acl2::m5d-engine-valid
                     acl2::m5d-reference-cursor acl2::m5d-logical-cursor))
     :do-not '(generalize)))))

(local
 (defthmd s14-terminal-prefix-supplies-pc103-hold-clocks
   (implies (and (natp rank) (<= 6 rank) (equal (+ rank (len samples)) 13)
                 (s14-terminal-window-prefix-p rank samples edge rom prior ref))
     (s14-pc103-before-terminal-clocks (- rank 6) prior samples))
   :hints (("Goal"
     :induct (s14-terminal-window-prefix-p rank samples edge rom prior ref)
     :in-theory (e/d (s14-terminal-window-prefix-p s14-terminal-window-clock-p
                      s14-terminal-window-pc s14-terminal-window-age
                      s14-pc103-before-terminal-clocks)
                    (s14-winner-native-command-fields m5d-vg-cursor-view
                     acl2::m5ds-phase acl2::m5d-engine-valid
                     acl2::m5d-reference-cursor acl2::m5d-logical-cursor))
     :do-not '(generalize)))))

(local
 (defthmd s14-terminal-publication-prefix-supplies-the-six-actual-pc102-edges
   (let ((samples (cons issue (append mid (list store)))))
     (implies (and (true-listp mid) (equal (len mid) 4)
                   (s14-terminal-window-prefix-p 0 samples edge rom initial issue-ref))
       (s14-winner-six-physical-clocks initial 102 issue mid store)))
   :hints (("Goal"
     :use ((:instance s14-terminal-window-prefix-splits-at-an-exact-appended-suffix
              (rank 1) (a mid) (b (list store))
              (prior (s14-public-native-high initial (car issue) (cadr issue)))
              (ref (acl2::m5ds-next issue edge rom issue-ref)))
           (:instance s14-terminal-prefix-supplies-pc102-middle-clocks
              (rank 1) (samples mid)
              (prior (s14-public-native-high initial (car issue) (cadr issue)))
              (ref (acl2::m5ds-next issue edge rom issue-ref))))
     :in-theory (union-theories '(s14-terminal-window-prefix-p s14-terminal-window-clock-p
          s14-winner-six-physical-clocks member-equal acl2::consp-of-append
          (:e natp) (:e <)
          (:e s14-terminal-window-pc) (:e s14-terminal-window-age)
          (:e endp) (:e equal) (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm s14-terminal-history-splits-thirteen-edges-at-issue-and-store
   (let* ((publication (take 6 samples))
          (issue (car samples)) (mid (take 4 (cdr samples)))
          (store (nth 5 samples)) (suffix (nthcdr 6 samples)))
     (implies (and (true-listp samples) (equal (len samples) 13))
       (and (equal samples (append publication suffix))
            (equal publication (cons issue (append mid (list store))))
            (true-listp mid) (equal (len mid) 4)
            (equal (len publication) 6) (equal (len suffix) 7))))
   :rule-classes nil
   :hints (("Goal"
     :use ((:instance acl2::take-as-append-and-nth (acl2::n 5) (acl2::l (cdr samples))))
     :in-theory (enable take nthcdr nth)
     :do-not-induct t))))

(defthmd s14-reached-thirteen-edge-witness-supplies-the-terminal-winner-window
  (b* (((list initial issue-ref edge samples) witness))
    (implies (and (s14-terminal-window-witness-p 13 witness rom prior ref)
                  (acl2::m5d-engine-valid rom ref))
      (s14-terminal-winner-windowp initial (car samples) (take 4 (cdr samples))
        (nth 5 samples) (nthcdr 6 samples) edge rom issue-ref prior ref)))
  :hints (("Goal"
    :use ((:instance s14-terminal-history-splits-thirteen-edges-at-issue-and-store (samples (cadddr witness)))
          (:instance s14-terminal-window-rank-identifies-the-exact-cursor
            (view (m5d-vg-cursor-view (car witness))) (rank 0))
          (:instance s14-terminal-window-prefix-splits-at-an-exact-appended-suffix
            (rank 0) (a (take 6 (cadddr witness))) (b (nthcdr 6 (cadddr witness)))
            (prior (car witness)) (ref (cadr witness)) (edge (caddr witness)))
          (:instance s14-terminal-fitted-and-reference-window-drives-append
            (a (take 6 (cadddr witness))) (b (nthcdr 6 (cadddr witness)))
            (prior (car witness)) (ref (cadr witness)) (edge (caddr witness)))
          (:instance s14-terminal-publication-prefix-supplies-the-six-actual-pc102-edges
            (initial (car witness)) (issue-ref (cadr witness)) (edge (caddr witness))
            (issue (car (cadddr witness))) (mid (take 4 (cdr (cadddr witness))))
            (store (nth 5 (cadddr witness))))
          (:instance s14-terminal-prefix-supplies-pc103-hold-clocks
            (rank 6) (samples (nthcdr 6 (cadddr witness))) (edge (caddr witness))
            (prior (s14-winner-drive (car witness) (take 6 (cadddr witness))))
            (ref (s14-terminal-original-run (take 6 (cadddr witness)) (caddr witness) rom (cadr witness))))
          (:instance s14-terminal-prefix-supplies-the-original-live-window
            (rank 0) (samples (cadddr witness))
            (prior (car witness)) (ref (cadr witness)) (edge (caddr witness))))
    :in-theory (union-theories '(s14-terminal-window-witness-p s14-terminal-winner-windowp
         (:type-prescription take) acl2::append-of-take-and-nthcdr (:e nfix)
         (:e posp) (:e natp) (:e <) (:e binary-+) (:e unary--)
         unicity-of-0 (:type-prescription len)
         (:e s14-terminal-window-pc) (:e s14-terminal-window-age)
         (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-aligned-terminal-clock-has-a-valid-original-engine
   (implies (s14-aligned-terminal-service-clockp rom prior phase ref rx)
     (acl2::m5d-engine-valid rom ref))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy
              (acl2::s ref) (acl2::pins (list 1 rx))))
     :in-theory (union-theories '(s14-aligned-terminal-service-clockp s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-window-discharges-the-joined-and-literal-terminal-winner-input
  (b* (((list initial issue-ref edge samples) witness))
    (implies (and (s14-aligned-terminal-service-clockp rom prior phase ref rx)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                    witness rom prior ref))
      (and (s14-terminal-winner-windowp initial (car samples) (take 4 (cdr samples))
             (nth 5 samples) (nthcdr 6 samples) edge rom issue-ref prior ref)
           (m5ds-terminal-winner-input (list 1 rx) rom prior ref)
           (equal (s14-native-retained-winner-word prior) (s14-m1-retained-winner ref rom))
           (equal (svex-env-lookup "winner"
                    (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))
                  (s14-m1-retained-winner ref rom)))))
  :hints (("Goal"
    :use (s14-terminal-clock-has-window-rank-thirteen
          s14-aligned-terminal-clock-has-a-valid-original-engine
          s14-reached-thirteen-edge-witness-supplies-the-terminal-winner-window
          (:instance s14-terminal-retained-winner-supplies-the-original-tape-and-uart-input
            (initial (car witness)) (issue-ref (cadr witness)) (edge (caddr witness))
            (issue (car (cadddr witness))) (mid (take 4 (cdr (cadddr witness))))
            (store (nth 5 (cadddr witness))) (suffix (nthcdr 6 (cadddr witness)))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-literal-service-history-from-reset-supplies-the-reached-terminal-winner
  (let* ((initial (s14-public-native-high (s14-native-cold powerup) 0 1))
         (original (acl2::tp-reset))
         (out (s14-terminal-window-history history 1 rom initial nil original nil))
         (prior (car out)) (phase (cadr out)) (ref (caddr out))
         (witness (cadddr out)) (samples (cadddr witness)))
    (implies (and (s14-terminal-window-history-inputs-p history 1 rom initial nil original)
                  (s14-aligned-terminal-service-clockp rom prior phase ref rx))
      (and (s14-terminal-winner-windowp (car witness) (car samples) (take 4 (cdr samples))
             (nth 5 samples) (nthcdr 6 samples) (caddr witness) rom (cadr witness) prior ref)
           (m5ds-terminal-winner-input (list 1 rx) rom prior ref)
           (equal (s14-native-retained-winner-word prior) (s14-m1-retained-winner ref rom))
           (equal (svex-env-lookup "winner"
                    (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))
                  (s14-m1-retained-winner ref rom)))))
  :hints (("Goal"
    :use ((:instance s14-physical-reset-clears-the-terminal-window-rank
            (prior (s14-native-cold powerup)) (rx 1))
          (:instance s14-finite-service-history-retains-the-current-terminal-window
            (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)) (witness nil))
          (:instance s14-reached-window-discharges-the-joined-and-literal-terminal-winner-input
            (prior (car (s14-terminal-window-history history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (phase (cadr (s14-terminal-window-history history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (ref (caddr (s14-terminal-window-history history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))
            (witness (cadddr (s14-terminal-window-history history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset) nil)))))
    :in-theory (union-theories '(s14-terminal-window-witness-p (:e posp) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; This bridge uses the joined service's existing readiness at earlier
; clocks. Its history ends before the terminal clock being discharged.
(defun s14-terminal-issue-operands-on-prefix-p (history edge rom prior ref)
  (declare (xargs :measure (acl2-count history)))
  (if (endp history) t
    (let ((pins (car history)))
      (and (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                         (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) 0))
             (s14-final-winner-issue-operands-match prior pins rom ref))
           (s14-terminal-issue-operands-on-prefix-p (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(local
 (defthmd s14-numerical-clock-supplies-the-window-clock-inputs
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (s14-service-numerical-clock-inputs pins rom prior ref)
                 (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) 0))
                   (s14-final-winner-issue-operands-match prior pins rom ref)))
     (s14-terminal-history-clock-inputs-p pins edge rom prior phase ref))
   :hints (("Goal"
     :use (s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
           (:instance acl2::m5ds-phase-run-has-old-busy
              (acl2::pins pins) (acl2::s ref)))
     :in-theory (union-theories '(s14-terminal-history-clock-inputs-p
          s14-joint-public-and-storage-alignment s14-service-numerical-clock-inputs
          m5ds-running-storage-and-health m5d-rkv-healthy-clock
          (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-terminal-aligned-prefix-induct (history edge rom prior phase ref)
  (declare (xargs :measure (acl2-count history)))
   (if (endp history) (list prior phase ref)
     (let ((pins (car history)))
       (s14-terminal-aligned-prefix-induct (cdr history) (1+ edge) rom
         (s14-public-native-high prior (car pins) (cadr pins))
         (s14-routed-uart-phase-next prior phase (car pins) (cadr pins))
         (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-joined-numerical-prefix-and-issue-operands-qualify-the-window-history
  (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-service-numerical-history-inputs history edge rom prior ref)
                (s14-terminal-issue-operands-on-prefix-p history edge rom prior ref))
    (s14-terminal-window-history-inputs-p history edge rom prior phase ref))
  :hints (("Goal"
    :induct (s14-terminal-aligned-prefix-induct history edge rom prior phase ref)
    :in-theory (union-theories '(s14-terminal-aligned-prefix-induct
          (:induction s14-terminal-aligned-prefix-induct) s14-terminal-window-history-inputs-p s14-service-numerical-history-inputs
          s14-terminal-issue-operands-on-prefix-p endp car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
     :use ((:instance s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
             (pins (car history)))
           (:instance s14-numerical-clock-supplies-the-window-clock-inputs
             (pins (car history))))
     :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-joined-prefix-from-reset-supplies-the-terminal-winner-input
  (let* ((initial (s14-public-native-high (s14-native-cold powerup) 0 1))
         (original (acl2::tp-reset))
         (out (s14-terminal-window-history history 1 rom initial nil original nil))
         (prior (car out)) (phase (cadr out)) (ref (caddr out)))
    (implies (and (s14-service-numerical-history-inputs history 1 rom initial original)
                  (s14-terminal-issue-operands-on-prefix-p history 1 rom initial original)
                  (s14-aligned-terminal-service-clockp rom prior phase ref rx))
      (and (m5ds-terminal-winner-input (list 1 rx) rom prior ref)
           (equal (s14-native-retained-winner-word prior) (s14-m1-retained-winner ref rom))
           (equal (svex-env-lookup "winner"
                    (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))
                  (s14-m1-retained-winner ref rom)))))
  :hints (("Goal"
    :use (s14-compulsory-reset-establishes-joint-public-and-storage-alignment
          s14-literal-service-history-from-reset-supplies-the-reached-terminal-winner
          (:instance s14-joined-numerical-prefix-and-issue-operands-qualify-the-window-history
            (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
