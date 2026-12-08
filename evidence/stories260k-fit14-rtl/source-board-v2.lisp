(in-package "SV")

(include-book "source-reset-rx-independence" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-refinement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-first-read" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s260-observed-board-trace (rows fall-first before-button before-lock powerup)
 (b* ((q (s260-rtl-boundary-from-initial-phase fall-first before-button before-lock))
      (pins (s260-rtl-service-pins rows q))
      (initial (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)))
   (s260-observed-trace pins initial (s260-source-configuration) 0 nil)))
(defthmd s260-raw-history-has-binary-service-pins
 (implies (and (s260-rtl-raw-history-p rows) (bitp a) (bitp b))
      (acl2::tp-pins-p (s260-expected-service-pins rows a b)))
 :hints (("Goal" :induct (s260-expected-service-pins rows a b) :in-theory (enable acl2::tp-pins-p s260-rtl-raw-history-p s260-rtl-raw-row-p s260-reset-qualification))))
(defthmd s260-reset-with-board-rx
 (equal (s260-observed-trace (cons (list 0 rx) history) (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup) (s260-source-configuration) 0 nil)
        (s260-observed-from-reset history powerup))
 :hints (("Goal" :use ((:instance stories260k-rtl-first-reset-rx-cannot-change-any-v2-record
          (rx1 rx) (rx2 1) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (fixed (s260-source-configuration)) (edge 0) (ghost nil)))
       :in-theory (union-theories '(s260-observed-from-reset) (theory 'minimal-theory)))))
(defthm stories260k-rtl-board-observer-starts-on-the-first-real-rise
 (b* ((pins (s260-expected-service-pins rows 0 0)))
   (implies (and (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock))
     (equal (s260-observed-board-trace rows fall-first before-button before-lock powerup)
            (if (consp rows) (s260-observed-from-reset (cdr pins) powerup) nil))))
 :hints (("Goal" :cases ((consp rows)) :use (stories260k-rtl-startup-pins-follow-two-sample-reset
      (:instance s260-reset-with-board-rx (rx (caddar rows)) (history (s260-expected-service-pins (cdr rows) 0 (s260-reset-qualification (caar rows) (cadar rows))))))
    :expand ((s260-expected-service-pins rows 0 0) (:free (prior fixed) (s260-observed-trace nil prior fixed 0 nil)))
    :in-theory (union-theories '(s260-observed-board-trace endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
(defthmd s260-canonical-suffix-v2
 (equal (acl2::tp-v2-matches (cons (list 0 rx) history) (s260-observed-from-reset history powerup) 0 rom state0)
        (acl2::tp-v2-matches history (cdr (s260-observed-from-reset history powerup)) 1 rom (acl2::tp-reset)))
 :hints (("Goal" :use (s260-compulsory-trace-is-nonempty
      stories260k-rtl-first-record-from-the-configured-source-is-the-compulsory-v2-reset
      (:instance s260-v2-reset-cons (pins history) (edge 0) (records (cdr (s260-observed-from-reset history powerup)))))
    :expand ((acl2::tp-v2-matches (cons (list 0 rx) history) (s260-observed-from-reset history powerup) 0 rom state0))
      :in-theory (union-theories '(s260-reset-reference-cycle (:e acl2::tp-tx-pin) (:e acl2::tp-get) (:e acl2::tp-reset)
                 (:e acl2::tp-v2-effects-okp) mv-nth (:e zp) (:e endp) endp atom (:e true-listp) (:e len) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e binary-+)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-board-v2-on-any-history-reduces-to-its-post-reset-suffix
 (b* ((pins (s260-expected-service-pins rows 0 0)) (records (s260-observed-board-trace rows fall-first before-button before-lock powerup)))
   (implies (and (consp rows) (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock))
      (equal (acl2::tp-v2-matches pins records 0 rom state0)
             (acl2::tp-v2-matches (cdr pins) (cdr (s260-observed-from-reset (cdr pins) powerup)) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :use (stories260k-rtl-board-observer-starts-on-the-first-real-rise
           (:instance s260-canonical-suffix-v2 (rx (caddar rows)) (history (s260-expected-service-pins (cdr rows) 0 (s260-reset-qualification (caar rows) (cadar rows))))))
     :expand ((s260-expected-service-pins rows 0 0)) :in-theory (union-theories '(endp atom cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
(defthmd s260-raw-history-has-binary-suffix
 (implies (s260-rtl-raw-history-p rows) (acl2::tp-pins-p (cdr (s260-expected-service-pins rows 0 0))))
 :hints (("Goal" :use ((:instance s260-raw-history-has-binary-service-pins (a 0) (b 0)))
    :expand ((acl2::tp-pins-p (s260-expected-service-pins rows 0 0))) :in-theory (union-theories '((:e bitp) (:e acl2::tp-pins-p) (:e cdr) acl2::default-cdr) (theory 'minimal-theory)))))
(defthm stories260k-rtl-raw-board-command-history-before-the-first-step-satisfies-v2
 (b* ((pins (s260-expected-service-pins rows 0 0)))
   (implies (and (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock)
                 (s260-before-accepted-step-p (cdr pins) 1 rom (acl2::tp-reset)))
       (acl2::tp-v2-matches pins (s260-observed-board-trace rows fall-first before-button before-lock powerup) 0 rom state0)))
 :hints (("Goal" :cases ((consp rows)) :use (stories260k-rtl-board-v2-on-any-history-reduces-to-its-post-reset-suffix
       stories260k-rtl-board-observer-starts-on-the-first-real-rise s260-raw-history-has-binary-suffix
       (:instance stories260k-rtl-every-command-history-before-an-accepted-step-satisfies-v2 (history (cdr (s260-expected-service-pins rows 0 0)))))
     :in-theory (union-theories '(s260-v2-empty endp atom) (theory 'minimal-theory)))
    ("Subgoal 2" :expand ((s260-expected-service-pins rows 0 0)) :in-theory (union-theories '(s260-v2-empty endp atom) (theory 'minimal-theory)))) :rule-classes nil)
(defthm stories260k-rtl-raw-board-history-through-the-first-compute-read-satisfies-v2
 (b* ((pins (s260-expected-service-pins rows 0 0)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
    (implies (and (consp rows) (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock)
             (equal (cdr pins) (append history (list (list 1 launch-rx) (list 1 fetch-rx))))
             (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
             (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp launch-rx) (bitp fetch-rx))
        (acl2::tp-v2-matches pins (s260-observed-board-trace rows fall-first before-button before-lock powerup) 0 rom state0)))
 :hints (("Goal" :use (stories260k-rtl-board-v2-on-any-history-reduces-to-its-post-reset-suffix
      stories260k-rtl-command-history-through-the-first-compute-read-satisfies-v2) :in-theory (theory 'minimal-theory))) :rule-classes nil)
