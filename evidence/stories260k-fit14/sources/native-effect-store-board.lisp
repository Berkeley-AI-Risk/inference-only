(in-package "SV")
(include-book "native-effect-store-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-store-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slot-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slow-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-store-original-sites-name-real-ports (pcs)
 (if (endp pcs) t
  (let ((site (s14-effect-store-site (car pcs))))
   (and (member-equal (nth 1 site) (s14-native-enable-site-range 27))
        (member-equal (nth 2 site) (s14-native-enable-site-range 27))
        (or (equal (car site) 7) (equal (car site) 127))
        (s14-store-original-sites-name-real-ports (cdr pcs))))))
(assert-event (s14-store-original-sites-name-real-ports (reverse (s14-native-enable-site-range 104))))
(local (defthmd s14-store-original-member-has-real-ports
 (implies (and (s14-store-original-sites-name-real-ports pcs) (member-equal pc pcs))
  (let ((site (s14-effect-store-site pc)))
   (and (member-equal (nth 1 site) (s14-native-enable-site-range 27))
        (member-equal (nth 2 site) (s14-native-enable-site-range 27))
        (or (equal (car site) 7) (equal (car site) 127)))))
 :hints (("Goal" :induct (len pcs) :in-theory (union-theories '((:induction len) s14-store-original-sites-name-real-ports
                                  member-equal endp) (theory 'minimal-theory))))))
(defthmd s14-store-site-gives-a-real-register-or-array-port-and-an-original-store-age
 (implies (and (member-equal pc (reverse (s14-native-enable-site-range 104))) (s14-store-site-cursor-p pc view))
    (and (member-equal (s14-store-original-port pc view) (s14-native-enable-site-range 27))
         (or (equal (nth 3 view) 7) (equal (nth 3 view) 127))))
 :hints (("Goal" :use ((:instance s14-store-original-member-has-real-ports (pcs (reverse (s14-native-enable-site-range 104)))))
    :in-theory (union-theories '(s14-store-original-port s14-store-site-cursor-p (:e s14-store-original-sites-name-real-ports)
                            (:e s14-native-enable-site-range) (:e reverse)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-store-all-original-normal-results-emit-one-measured-write-and-hold-owner
 (b* ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      (view (m5d-vg-cursor-view prior)) (i (s14-store-original-port pc view))
      ((mv rec next) (s14-physical-record pre post edge ghost)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
       (s14-effect-old-service-fields-agree prior s) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
       (not (s14-effect-m1-clear-p (s14-m1-received-frame s)))
       (member-equal pc (reverse (s14-native-enable-site-range 104))) (s14-store-site-cursor-p pc view)
       (not (s14-event-cursor-can-complete view)))
    (and (equal (cadr rec) (list (s14-store-lane-event i (car ghost) pre)))
         (equal next (list (car ghost) (append (cadr ghost) nil))))))
 :hints (("Goal" :use
    (s14-event-original-running-service-establishes-the-actual-public-controls
     s14-event-observer-sees-no-early-completion-away-from-the-last-instruction-and-lane
     s14-store-actual-94-strobe-sample-selects-only-the-original-write-bank-at-all-sites
     (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :age))
     (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
     (:instance s14-store-site-gives-a-real-register-or-array-port-and-an-original-store-age (view (m5d-vg-cursor-view prior)))
     (:instance s14-effect-numerical-cursor-state-knows-the-old-slow-issue-bits (rst 1))
     (:instance s14-away-physically-inhibits-every-issue-and-terminal-alias (rst 1))
     (:instance s14-store-all-27-physical-word-lanes-emit-exactly-one-write-and-hold-the-fetch-history
        (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
        (i (s14-store-original-port pc (m5d-vg-cursor-view prior)))))
   :in-theory (union-theories '(s14-effect-outside-issue-p s14-effect-physical-issue-off s14-effect-old-slow-controls-known
       s14-effect-store-one-hot (:e strip-cars) (:e member-equal) (:e s14-effect-coordinate-index)
       (:e s14-snapshot-classify-strobes) (:e bitp) mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
