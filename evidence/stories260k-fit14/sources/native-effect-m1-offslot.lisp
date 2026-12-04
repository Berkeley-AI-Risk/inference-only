(in-package "SV")
(include-book "native-effect-offslot-strobes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-phases" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "native-effect-slot-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slow-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-offslot-original-clock-is-empty
 (let ((age (nfix (acl2::tp-get :age s))))
  (implies (and (eql (car pins) 1) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
      (not (s14-effect-m1-clear-p (s14-m1-received-frame s)))
      (or (equal age 7) (equal age 127)) (not (s14-m1-slot-final-p s rom)))
     (and (equal (mv-nth 1 (acl2::tp-cycle pins edge rom s)) nil) (equal (mv-nth 2 (acl2::tp-cycle pins edge rom s)) nil))))
 :hints (("Goal" :use s14-original-running-reference-observes-only-its-phase-and-cannot-prematurely-commit
   :in-theory (union-theories '(s14-m1-instruction-effects s14-m1-active-completion-p (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-offslot-native-cursor-precludes-the-terminal-coordinates
 (implies (s14-offslot-cursor-p pc view)
    (and (or (equal (nth 3 view) 7) (equal (nth 3 view) 127)) (not (s14-event-cursor-can-complete view))))
 :hints (("Goal" :cases ((equal (nfix pc) 103))
    :in-theory (union-theories '(s14-offslot-cursor-p s14-offslot-age s14-event-cursor-can-complete
              nfix (:e s14-effect-store-site) (:e car)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-offslot-physical-engines-rest
 (let ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx)))
 (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
             (s14-offslot-cursor-p pc (m5d-vg-cursor-view prior)))
   (and (not (eql (s14-control-sample :age pre) 0)) (s14-effect-physical-issue-off pre post))))
 :hints (("Goal" :use ((:instance s14-offslot-native-cursor-precludes-the-terminal-coordinates (view (m5d-vg-cursor-view prior)))
     (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :age))
     (:instance s14-effect-numerical-cursor-state-knows-the-old-slow-issue-bits (rst 1))
     (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
     (:instance s14-away-physically-inhibits-every-issue-and-terminal-alias (rst 1)))
    :in-theory (union-theories '(s14-effect-outside-issue-p s14-effect-physical-issue-off s14-effect-old-slow-controls-known
      (:e strip-cars) (:e member-equal) (:e s14-effect-coordinate-index) (:e s14-snapshot-classify-strobes) (:e bitp))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-effect-m1-and-board-are-both-quiet-on-the-writeback-age-of-the-other-engine-length
 (b* ((pins (list 1 rx)) (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      (view (m5d-vg-cursor-view prior))
      ((mv rec gh) (s14-physical-record pre post edge ghost)) ((mv & effects commit) (acl2::tp-cycle pins edge rom s)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
       (s14-effect-old-service-fields-agree prior s) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
       (not (s14-effect-m1-clear-p (s14-m1-received-frame s))) (member-equal pc (reverse (s14-native-enable-site-range 104)))
       (s14-offslot-cursor-p pc view) (equal (nth 3 view) (nfix (acl2::tp-get :age s))) (not (s14-m1-slot-final-p s rom)))
    (and (equal effects nil) (equal (cadr rec) effects) (acl2::tp-v2-effects-okp effects (cadr rec)) (equal commit nil)
         (equal gh (list (car ghost) (append (cadr ghost) nil))))))
 :hints (("Goal" :use (s14-event-original-running-service-establishes-the-actual-public-controls
      s14-event-observer-sees-no-early-completion-away-from-the-last-instruction-and-lane
      (:instance s14-offslot-native-cursor-precludes-the-terminal-coordinates (view (m5d-vg-cursor-view prior)))
      s14-offslot-physical-engines-rest s14-offslot-real-104-site-sample-is-zero-on-the-age-reserved-for-the-other-engine-length
      (:instance s14-effect-quiescent-owner-record-is-only-clear-or-the-physical-tape-write
           (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx)))
      (:instance s14-offslot-original-clock-is-empty (pins (list 1 rx))))
    :in-theory (union-theories '((:e ash) (:e bitp) (:e binary-append) (:e acl2::tp-v2-effects-okp)
              mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
