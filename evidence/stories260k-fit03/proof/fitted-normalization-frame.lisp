; Follow the fitted final normalization row and every physical RAM write into the scoring frame.
(in-package "SV")
(include-book "fitted-normalization-store"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-frame-coordinate (slot row pos)
 (cond ((< slot 8) (list 1 0 94 slot row 0 0 0 pos pos))
       ((< slot 16) (list 1 0 95 (- slot 8) row 0 0 0 pos pos))
       ((< slot 144) (list 1 0 96 (- slot 16) row 0 0 0 pos pos))
       (t (ts-norm-cursor (- slot 144) row pos))))
(defun ts-frame-after-row (row pos)
 (if (< row 63) (ts-frame-coordinate 0 (1+ row) pos) (list 1 0 98 0 0 0 0 0 pos pos)))

(defun ts-frame-one-sized-step (slot row pos)
 (let ((s (ts-frame-coordinate slot row pos)))
    (and (ts-body-canonical-active-p s)
         (equal (ts-body-next-coordinate s)
                (if (< slot 151) (ts-frame-coordinate (1+ slot) row pos) (ts-frame-after-row row pos))))))
(defun ts-frame-case-name (slot) (acl2::packn-pos (list 'ts-frame-row-clock- slot) 'ts-frame-one-sized-step))
(defun ts-frame-case-events (n)
 (if (zp n) nil
   (cons `(local (fgl::def-fgl-thm ,(ts-frame-case-name (1- n))
            (ts-frame-one-sized-step ,(1- n) (loghead 6 row) (loghead 7 pos)) :rule-classes nil))
         (ts-frame-case-events (1- n)))))
(defun ts-frame-group-cases (n)
 (if (zp n) nil (cons (list 'equal 'slot (1- n)) (ts-frame-group-cases (1- n)))))
(defun ts-frame-case-uses (n)
 (if (zp n) nil (cons (ts-frame-case-name (1- n)) (ts-frame-case-uses (1- n)))))
(make-event (cons 'progn (reverse (ts-frame-case-events 152))))
(defun ts-frame-slot-p (slot) (and (unsigned-byte-p 8 slot) (< slot 152)))
(make-event
 `(defthmd ts-frame-one-step-for-every-instruction-and-age
    (implies (and (ts-frame-slot-p slot) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos))
             (ts-frame-one-sized-step slot row pos))
    :hints (("Goal" :cases ,(ts-frame-group-cases 152)
              :use ,(ts-frame-case-uses 152)
              :in-theory (union-theories '(ts-frame-slot-p unsigned-byte-p integer-range-p (:e expt)
                  acl2::loghead-identity (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-frame-no-store-pc ()
 (svex-call 'bitor (list (m5d-vg-test '=== (ts-launch-observe :pc) 94)
  (svex-call 'bitor (list (m5d-vg-test '=== (ts-launch-observe :pc) 95) (m5d-vg-test '=== (ts-launch-observe :pc) 96))))))
(defun ts-frame-checked-enable ()
 (svex-call '?* (list (svex-call '=== (list (ts-frame-no-store-pc) 1)) (ts-head-activation-write-enable) 0)))
(make-event
 (b* ((lhs (ts-frame-checked-enable)) (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs 0) nil)))
   (value `(defthmd ts-frame-three-compute-instructions-disable-the-write-port
            (equal (svex-eval (ts-frame-checked-enable) env) 0)
            :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                   (lhs (ts-frame-checked-enable)) (rhs 0) (masks nil) (proof ',pf)))
            :in-theory (union-theories '((:e ts-frame-checked-enable) (:e s14-public-bit-difference)
                (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                ts-sampler-no-masks-allow-any-environment ts-row-eval-of-integer (:e integerp) (:e equal))
              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(local (defthmd ts-frame-actual-pc-selects-the-preserved-write-enable
 (implies (member-equal (svex-eval (ts-launch-observe :pc) env) '(94 95 96))
      (equal (svex-eval (ts-frame-no-store-pc) env) 1))
 :hints (("Goal" :in-theory (enable ts-frame-no-store-pc m5d-vg-test s14-public-limit-term
                         svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec 4vec-bitor)
          :do-not-induct t))))
(defthmd ts-frame-the-earlier-three-instructions-leave-the-activation-port-disabled
 (implies (member-equal (svex-eval (ts-launch-observe :pc) env) '(94 95 96))
    (equal (svex-eval (ts-head-activation-write-enable) env) 0))
 :hints (("Goal" :use (ts-frame-three-compute-instructions-disable-the-write-port
             ts-frame-actual-pc-selects-the-preserved-write-enable
                (:instance ts-probability-true-guard-selects-the-expression
                  (en (ts-frame-no-store-pc)) (rhs (ts-head-activation-write-enable))))
          :in-theory (union-theories '(ts-frame-checked-enable) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-frame-the-earlier-three-instructions-preserve-every-column
  (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 6 probe)
                (member-equal (svex-eval (ts-launch-observe :pc) (ts-row-edge-env rst rx prior)) '(94 95 96)))
           (equal (ts-head-activation-column-word probe (ts-row-state-after prior (list rst rx)))
                  (ts-head-activation-column-word probe prior)))
  :hints (("Goal"
           :use ((:instance ts-frame-the-earlier-three-instructions-leave-the-activation-port-disabled
                            (env (ts-row-edge-env rst rx prior)))
                 ts-head-activation-write-clock-is-the-physical-update
                 (:instance ts-head-activation-write-syntax-denotes-the-port
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-activation-register-is-observed-from-the-physical-state
                            (name "ram_MEM"))
                 (:instance ts-head-activation-column-ignores-framing
                            (column probe)
                            (word (svex-eval (ts-head-activation-current-register "ram_MEM")
                                             (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '(ts-head-activation-column-word (:e member-equal) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))


(defun ts-frame-stop-state (slot row pos)
  (if (equal slot 152) (ts-frame-after-row row pos) (ts-frame-coordinate slot row pos)))
(local (defthmd ts-frame-a-row-clock-is-before-scoring
 (and (< (nth 2 (ts-frame-coordinate slot row pos)) 99)
      (implies (< slot 144) (member-equal (nth 2 (ts-frame-coordinate slot row pos)) '(94 95 96))))
 :hints (("Goal" :in-theory (union-theories '(ts-frame-coordinate ts-norm-cursor nth member-equal (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd ts-frame-the-actual-program-counter-is-its-coordinate-field
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))))))
(defthmd ts-frame-the-real-clock-advances-the-row-and-preserves-the-frame-before-saturation
 (let* ((env (ts-row-edge-env rst rx prior)) (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))) (after (ts-row-state-after prior (list rst rx))))
   (implies (and (ts-frame-slot-p slot) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
                 (equal (ts-body-state env) (ts-frame-coordinate slot row pos))
                 (bitp rst) (bitp rx) (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-engine-ready-p env))
     (and (equal (ts-body-state next) (ts-frame-stop-state (1+ slot) row pos))
          (implies (and (< slot 144) (unsigned-byte-p 6 probe))
            (equal (ts-head-activation-column-word probe after) (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :use (ts-frame-one-step-for-every-instruction-and-age ts-frame-a-row-clock-is-before-scoring
          (:instance ts-frame-the-actual-program-counter-is-its-coordinate-field (env (ts-row-edge-env rst rx prior)))
          (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-row-edge-env rst rx prior)))
          (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-row-edge-env rst rx prior)))
          ts-body-fitted-clock-advances-the-program-and-decrements-the-budget
          ts-frame-the-earlier-three-instructions-preserve-every-column)
         :in-theory (union-theories '(ts-frame-one-sized-step ts-frame-stop-state ts-frame-slot-p
               unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-frame-a-nonempty-row-prefix-has-an-active-slot
 (implies (and (natp slot) (natp stop) (<= stop 152) (equal (+ slot (len pins)) stop) (consp pins))
   (and (ts-frame-slot-p slot) (not (equal slot 152)) (natp (1+ slot))
        (equal (+ (1+ slot) (len (cdr pins))) stop) (implies (<= stop 144) (< slot 144))))
 :hints (("Goal" :expand ((len pins)) :in-theory (enable ts-frame-slot-p unsigned-byte-p integer-range-p)
          :do-not-induct t))))
(local (defthmd ts-frame-one-interval-edge-supplies-the-next-coordinate
 (implies (and (consp pins) (natp slot) (natp stop) (<= stop 152) (equal (+ slot (len pins)) stop)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p pins prior)
               (equal (ts-body-current (append pins future) prior) (ts-frame-stop-state slot row pos)))
   (let ((after (ts-row-state-after prior (car pins))))
     (and (ts-run-contacts-p (cdr pins) after)
          (equal (ts-body-current (append (cdr pins) future) after) (ts-frame-stop-state (1+ slot) row pos))
          (implies (and (<= stop 144) (unsigned-byte-p 6 probe))
             (equal (ts-head-activation-column-word probe after) (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :use (ts-frame-a-nonempty-row-prefix-has-an-active-slot
        (:instance ts-frame-the-real-clock-advances-the-row-and-preserves-the-frame-before-saturation
           (rst (caar pins)) (rx (cadar pins)) (next-rst (caar (append (cdr pins) future)))
           (next-rx (cadar (append (cdr pins) future)))))
    :expand ((ts-run-contacts-p pins prior) (binary-append pins future) (ts-frame-stop-state slot row pos))
    :in-theory (union-theories '(ts-body-current ts-head-clock-state-after-uses-the-two-pin-bits endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-frame-every-prefix-of-a-row-delivers-its-exact-coordinate
 (implies (and (natp slot) (natp stop) (<= stop 152) (equal (+ slot (len pins)) stop)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p pins prior)
               (equal (ts-body-current (append pins future) prior) (ts-frame-stop-state slot row pos)))
   (let ((after (ts-row-replay pins prior)))
    (and (equal (ts-body-current future after) (ts-frame-stop-state stop row pos))
         (implies (and (<= stop 144) (unsigned-byte-p 6 probe))
             (equal (ts-head-activation-column-word probe after) (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :induct (ts-clearing-window-induct pins prior slot)
    :in-theory (union-theories '((:induction ts-clearing-window-induct) ts-row-replay endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-frame-a-nonempty-row-prefix-has-an-active-slot ts-frame-one-interval-edge-supplies-the-next-coordinate)
    :expand ((ts-row-replay pins prior)) :in-theory (union-theories '(endp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use ((:instance commutativity-of-+ (x slot) (y 0))) :expand ((len pins) (ts-row-replay pins prior) (binary-append pins future))
    :in-theory (union-theories '(endp acl2::unicity-of-0 (:e binary-+) (:e equal) fix natp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-frame-running-pins-are-uncancelled
 (implies (ts-run-contacts-p pins prior) (ts-clearing-clock-pins-p pins prior))
 :hints (("Goal" :induct (ts-run-contacts-p pins prior)
          :in-theory (union-theories '((:induction ts-run-contacts-p) ts-run-contacts-p ts-clearing-clock-pins-p endp)
                                      (theory 'minimal-theory))))))
(local (defthmd ts-frame-row-pins-supply-the-two-windows
  (equal (ts-run-contacts-p (append prep tail) prior)
         (and (ts-run-contacts-p prep prior) (ts-run-contacts-p tail (ts-row-replay prep prior))))
  :hints (("Goal" :induct (ts-row-replay prep prior)
           :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-run-contacts-p binary-append
                     endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-frame-replay-of-two-windows
 (equal (ts-row-replay (append prep tail) prior) (ts-row-replay tail (ts-row-replay prep prior)))
 :hints (("Goal" :induct (ts-row-replay prep prior)
          :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay binary-append endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-frame-positive-length-means-there-is-an-input
  (implies (< 0 (len first)) (consp first))
  :hints (("Goal" :cases ((consp first)) :expand ((len first)) :in-theory (union-theories '(endp (:e <)) (theory 'minimal-theory))))))
(local (defthmd ts-frame-start-does-not-depend-on-later-pins
 (implies (consp first) (equal (ts-body-current (append first following) prior) (ts-body-current first prior)))
 :hints (("Goal" :expand ((binary-append first following)) :in-theory (union-theories '(ts-body-current endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))))))
(defun ts-frame-saturation-input (last-eight prep prior)
 (svex-eval (ts-norm-a "a_q" nil)
     (ts-row-edge-env (caar last-eight) (cadar last-eight) (ts-row-replay prep prior))))
(defun ts-frame-valid-row-p (prep last-eight prior)
 (and (equal (len prep) 144) (equal (len last-eight) 8)
      (ts-run-contacts-p prep prior) (ts-run-contacts-p last-eight (ts-row-replay prep prior))
      (unsigned-byte-p 64 (ts-frame-saturation-input last-eight prep prior))))
(defun ts-frame-row-result (last-eight prep prior) (ts-norm-reference-word (ts-frame-saturation-input last-eight prep prior)))
(defun ts-frame-next-row (last-eight prep prior) (ts-row-replay last-eight (ts-row-replay prep prior)))
(defthmd ts-frame-a-complete-row-stores-its-saturated-quotient-and-advances
 (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
               (equal (ts-body-current prep prior) (ts-frame-coordinate 0 row pos))
               (ts-frame-valid-row-p prep last-eight prior))
   (let ((after (ts-frame-next-row last-eight prep prior)))
    (and (equal (ts-body-current future after) (ts-frame-after-row row pos))
         (equal (ts-head-activation-column-word probe after)
                (if (equal probe row) (ts-frame-row-result last-eight prep prior)
                    (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :use ((:instance ts-frame-every-prefix-of-a-row-delivers-its-exact-coordinate
              (slot 0) (stop 144) (pins prep) (future last-eight))
      (:instance ts-frame-every-prefix-of-a-row-delivers-its-exact-coordinate
              (slot 144) (stop 152) (pins last-eight) (prior (ts-row-replay prep prior)))
      (:instance ts-frame-running-pins-are-uncancelled (pins last-eight) (prior (ts-row-replay prep prior)))
      (:instance ts-norm-eight-uncancelled-clocks-store-the-reference-saturation (pins last-eight) (prior (ts-row-replay prep prior)))
      (:instance ts-frame-positive-length-means-there-is-an-input (first prep))
      (:instance ts-frame-positive-length-means-there-is-an-input (first last-eight)))
    :in-theory (union-theories '(ts-frame-start-does-not-depend-on-later-pins ts-frame-valid-row-p ts-frame-row-result ts-frame-next-row
         ts-frame-saturation-input ts-frame-stop-state ts-frame-coordinate (:e natp) (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun ts-frame-rows-p (sections prior)
 (if (endp sections) t
  (let ((prep (caar sections)) (clip (cadar sections)))
    (and (ts-frame-valid-row-p prep clip prior)
         (ts-frame-rows-p (cdr sections) (ts-frame-next-row clip prep prior))))))
(defun ts-frame-row-pins (sections)
 (if (endp sections) nil
     (append (caar sections) (cadar sections) (ts-frame-row-pins (cdr sections)))))
(defun ts-frame-quotient-for-column (probe row sections prior)
 (declare (xargs :measure (len sections)))
 (if (endp sections) 0
  (let ((prep (caar sections)) (clip (cadar sections)))
    (if (equal probe row) (ts-frame-saturation-input clip prep prior)
       (ts-frame-quotient-for-column probe (1+ row) (cdr sections) (ts-frame-next-row clip prep prior))))))
(defun ts-frame-row-walk (row sections prior)
 (declare (xargs :measure (len sections)))
 (if (endp sections) (list row prior)
      (ts-frame-row-walk (1+ row) (cdr sections) (ts-frame-next-row (cadar sections) (caar sections) prior))))

(local (defthm ts-frame-a-nonempty-list-of-remaining-rows-starts-with-a-valid-column
 (implies (and (natp row) (consp sections) (equal (+ row (len sections)) 64))
   (and (unsigned-byte-p 6 row) (natp (1+ row)) (equal (+ (1+ row) (len (cdr sections))) 64)
        (iff (< row 63) (consp (cdr sections))) (implies (not (consp (cdr sections))) (equal row 63))))
 :rule-classes nil
 :hints (("Goal" :cases ((consp (cdr sections))) :expand ((len sections) (len (cdr sections)))
          :in-theory (enable unsigned-byte-p integer-range-p) :do-not-induct t))))
(local (defthmd ts-frame-the-first-row-supplies-the-next-row-entry-and-written-cell
 (implies (and (consp sections) (natp row) (equal (+ row (len sections)) 64) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
               (equal (ts-body-current (caar sections) prior) (ts-frame-coordinate 0 row pos)) (ts-frame-rows-p sections prior))
   (let* ((prep (caar sections)) (clip (cadar sections)) (after (ts-frame-next-row clip prep prior)))
     (and (ts-frame-rows-p (cdr sections) after)
      (implies (consp (cdr sections))
        (equal (ts-body-current (caar (cdr sections)) after) (ts-frame-coordinate 0 (1+ row) pos)))
      (implies (not (consp (cdr sections))) (equal (ts-body-current future after) (list 1 0 98 0 0 0 0 0 pos pos)))
      (equal (ts-head-activation-column-word probe after)
             (if (equal probe row) (ts-frame-row-result clip prep prior) (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :use (ts-frame-a-nonempty-list-of-remaining-rows-starts-with-a-valid-column
          (:instance ts-frame-a-complete-row-stores-its-saturated-quotient-and-advances
                     (prep (caar sections)) (last-eight (cadar sections)) (future (caar (cdr sections))))
          (:instance ts-frame-a-complete-row-stores-its-saturated-quotient-and-advances
                     (prep (caar sections)) (last-eight (cadar sections))))
          :expand ((ts-frame-rows-p sections prior))
          :in-theory (union-theories '(ts-frame-after-row endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-frame-one-row-of-replay
 (implies (consp sections)
   (equal (ts-row-replay (ts-frame-row-pins sections) prior)
          (ts-row-replay (ts-frame-row-pins (cdr sections)) (ts-frame-next-row (cadar sections) (caar sections) prior))))
 :hints (("Goal" :expand ((ts-frame-row-pins sections)) :in-theory (union-theories '(ts-frame-replay-of-two-windows
                        ts-frame-next-row endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-frame-remaining-rows-cover-a-probed-column
  (implies (and (natp row) (unsigned-byte-p 6 probe))
      (and (iff (<= row probe) (or (equal row probe) (<= (1+ row) probe)))
           (implies (equal row 64) (not (<= row probe)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-frame-an-empty-row-list-preserves-its-prior
  (implies (not (consp sections)) (equal (ts-row-replay (ts-frame-row-pins sections) prior) prior))
  :hints (("Goal" :expand ((ts-frame-row-pins sections)) :in-theory (union-theories '(ts-row-replay endp (:e endp)) (theory 'minimal-theory))))))
(defthmd ts-frame-every-reached-column-gets-its-own-saturated-quotient
 (implies (and (natp row) (equal (+ row (len sections)) 64) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
               (implies (consp sections) (equal (ts-body-current (caar sections) prior) (ts-frame-coordinate 0 row pos)))
               (ts-frame-rows-p sections prior))
   (let ((after (ts-row-replay (ts-frame-row-pins sections) prior)))
    (and (implies (consp sections) (equal (ts-body-current future after) (list 1 0 98 0 0 0 0 0 pos pos)))
         (equal (ts-head-activation-column-word probe after)
                (if (<= row probe) (ts-norm-reference-word (ts-frame-quotient-for-column probe row sections prior))
                      (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :induct (ts-frame-row-walk row sections prior)
    :in-theory (union-theories '((:induction ts-frame-row-walk) endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-frame-a-nonempty-list-of-remaining-rows-starts-with-a-valid-column
        ts-frame-the-first-row-supplies-the-next-row-entry-and-written-cell ts-frame-remaining-rows-cover-a-probed-column)
    :expand ((:free (col r) (ts-frame-quotient-for-column col r sections prior)))
    :in-theory (union-theories '(ts-frame-one-row-of-replay ts-frame-row-result ts-frame-an-empty-row-list-preserves-its-prior endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                               (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use (ts-frame-remaining-rows-cover-a-probed-column (:instance commutativity-of-+ (x row) (y 0)))
    :expand ((len sections) (ts-frame-row-pins sections))
    :in-theory (union-theories '(endp ts-row-replay natp fix acl2::unicity-of-0 (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-frame-length-of-appended-windows
 (equal (len (append a b)) (+ (len a) (len b)))
 :hints (("Goal" :induct (len a) :in-theory (enable len binary-append)))))
(local (defthmd ts-frame-add-one-row-to-the-length
 (equal (+ 144 8 (* 152 (len tail))) (* 152 (1+ (len tail))))
 :hints (("Goal" :in-theory (disable len)))))
(defthmd ts-frame-complete-row-history-has-one-hundred-fifty-two-clocks-per-column
 (implies (ts-frame-rows-p sections prior) (equal (len (ts-frame-row-pins sections)) (* 152 (len sections))))
 :hints (("Goal" :induct (ts-frame-row-walk row sections prior)
    :in-theory (union-theories '((:induction ts-frame-row-walk) ts-frame-row-pins ts-frame-rows-p ts-frame-valid-row-p
                     ts-frame-length-of-appended-windows ts-frame-add-one-row-to-the-length len endp (:e len)
                     (:e binary-*) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-frame-the-sixty-four-complete-rows-establish-the-vocabulary-input-frame
 (implies (and (equal (len sections) 64) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
               (equal (ts-body-current (caar sections) prior) (ts-frame-coordinate 0 0 pos))
               (ts-frame-rows-p sections prior))
   (let ((after (ts-row-replay (ts-frame-row-pins sections) prior)))
    (and (equal (len (ts-frame-row-pins sections)) 9728)
         (equal (ts-body-current future after) (list 1 0 98 0 0 0 0 0 pos pos))
         (equal (ts-head-activation-column-word probe after)
                (ts-norm-reference-word (ts-frame-quotient-for-column probe 0 sections prior))))))
 :hints (("Goal" :use ((:instance ts-frame-every-reached-column-gets-its-own-saturated-quotient (row 0))
        (:instance ts-frame-positive-length-means-there-is-an-input (first sections))
        ts-frame-complete-row-history-has-one-hundred-fifty-two-clocks-per-column)
    :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e natp) (:e binary-*) (:e expt) (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun-sk ts-frame-quotients-match-normalization-p (sections prior normalized tape)
  (forall col (implies (unsigned-byte-p 6 col)
       (equal (logext 16 (ts-norm-reference-word (ts-frame-quotient-for-column col 0 sections prior)))
              (acl2::tp-read (list :n col) normalized (acl2::stories260k-fixed-rom) tape)))))
(defthmd ts-frame-quotients-of-the-reached-rows-suffice-for-the-trained-vocabulary-frame
 (let ((after (ts-row-replay (ts-frame-row-pins sections) prior)))
  (implies (and (equal (len sections) 64) (unsigned-byte-p 7 pos)
               (equal (ts-body-current (caar sections) prior) (ts-frame-coordinate 0 0 pos))
               (ts-frame-rows-p sections prior) (ts-frame-quotients-match-normalization-p sections prior normalized tape))
     (ts-head-logit-frame-realizes-reference-normalization-p after normalized tape)))
 :hints (("Goal" :use ((:instance ts-frame-the-sixty-four-complete-rows-establish-the-vocabulary-input-frame
             (future nil) (probe (ts-head-logit-frame-realizes-reference-normalization-p-witness
                         (ts-row-replay (ts-frame-row-pins sections) prior) normalized tape)))
          (:instance ts-frame-quotients-match-normalization-p-necc (col (ts-head-logit-frame-realizes-reference-normalization-p-witness
                         (ts-row-replay (ts-frame-row-pins sections) prior) normalized tape))))
     :in-theory (union-theories '(ts-head-logit-frame-realizes-reference-normalization-p ts-norm-reference-is-sixteen-bits)
                         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
