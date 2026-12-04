(in-package "SV")
(include-book "routed-command-launch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd m5ds-authentic-launch-plan-projection (equal (car (acl2::m5d-reference-cursor ref)) (acl2::tp-get :plan ref))
 :hints (("Goal" :in-theory (enable acl2::m5d-reference-cursor)))))
(local (defthmd m5ds-authentic-launch-position-bound
 (implies (and (unsigned-byte-p 7 cached) (integerp length) (< 0 length) (<= length 128) (< cached length))
   (and (natp cached) (unsigned-byte-p 7 (1- length)) (<= cached (1- length))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p)))))
(local (defthmd m5ds-authentic-launch-initial-plan
 (implies (and (unsigned-byte-p 7 cached) (integerp length) (< 0 length) (<= length 128) (< cached length))
  (equal (acl2::m5d-logical-cursor (list 1 0 0 0 0 0 0 0 cached (1- length)))
         (list (acl2::tp-plan cached (- length cached)) 0 0)))
 :hints (("Goal" :use (m5ds-authentic-launch-position-bound
     (:instance acl2::m5d-entry-is-precisely-the-requested-tp-plan (acl2::pos cached) (acl2::limit (1- length))))
    :in-theory (e/d (unsigned-byte-p) (acl2::m5d-logical-cursor acl2::tp-plan)) :do-not-induct t))))
(defthmd m5ds-new-model-entry-and-the-original-cursor-cache-advance-from-actual-public-inputs
 (let ((rx (cadr pins)) (next (acl2::m5ds-next pins edge rom ref)))
  (implies (and (equal (acl2::m5ds-phase pins ref) :launch) (bitp rx) (equal (car pins) 1) (s14-native-legal-control-statep prior)
      (m5ds-five-previous-owner-fields prior ref) (m5ds-old-public-cache-agreement prior ref)
      (equal (nth 1 (m5d-vg-cursor-view prior)) 0)
        (m5ds-cache-engine-invariant rom prior ref))
    (m5ds-cache-engine-invariant rom (s14-public-native-high prior 1 rx) next)))
 :hints (("Goal" :use ((:instance acl2::m5ds-phase-launch-or-append-is-idle (acl2::pins pins) (acl2::s ref))
    (:instance acl2::m5ds-phase-launch-has-admitted-length (acl2::pins pins) (acl2::s ref))
    (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage (acl2::pins pins) (acl2::s ref) (acl2::rom rom) (acl2::edge edge))
    (:instance acl2::m5d-generated-plan-contains-only-live-blocks (acl2::pos (nfix (acl2::tp-get :cached ref)))
      (acl2::n (- (len (acl2::tp-get :tape ref)) (nfix (acl2::tp-get :cached ref)))))
    (:instance m5ds-authentic-launch-initial-plan (cached (m5d-kv-entry-cached prior)) (length (m5d-kv-entry-length prior)))
    (:instance m5ds-authentic-launch-plan-projection (ref (acl2::m5ds-next pins edge rom ref)))
    m5ds-actual-launch-is-in-the-exact-cached-range-of-the-old-service
    (:instance m5ds-physical-accepted-original-command-establishes-the-cursor-and-keeps-the-cached-words (ram (acl2::tp-get :ram ref))))
   :in-theory (union-theories '(m5ds-cache-engine-invariant
      m5d-active-state-p m5d-canonical-running nth (:e member-equal) member-equal (:e car) (:e cdr) (:e equal)
      (:t len) car-cons cdr-cons (:e zp) (:e binary-+) acl2::fold-consts-in-+)
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun m5ds-released-owner-and-engine-inputs (pins rom prior ref)
 (let ((phase (acl2::m5ds-phase pins ref)) (rx (cadr pins)))
  (and (bitp (car pins)) (bitp rx)
    (or (member-eq phase '(:reset :clear))
        (and (s14-native-legal-control-statep prior) (m5ds-old-public-owner-agreement prior ref)
          (case phase
            (:run (m5ds-running-storage-and-health rom prior ref rx))
            (:launch (and (m5ds-old-public-cache-agreement prior ref) (equal (nth 1 (m5d-vg-cursor-view prior)) 0)))
            (otherwise t))
          (m5ds-terminal-winner-input pins rom prior ref))))))
(local (defthmd m5ds-nonreset-is-released
 (implies (not (equal (acl2::m5ds-phase pins ref) :reset)) (equal (car pins) 1))
 :hints (("Goal" :in-theory (e/d (acl2::m5ds-phase) (acl2::tp-get acl2::m5ds-frame acl2::tp-kind acl2::tp-token)) :do-not-induct t))))
(local (defthmd m5ds-earlier-cache-phase-obligations-off-launch
 (implies (and (not (equal (acl2::m5ds-phase pins ref) :launch)) (m5ds-released-owner-and-engine-inputs pins rom prior ref))
          (m5ds-cache-phase-inputs pins rom prior ref))
 :hints (("Goal" :cases ((member-eq (acl2::m5ds-phase pins ref) '(:reset :clear)) (equal (acl2::m5ds-phase pins ref) :run))
    :use (m5ds-five-raw-register-views-are-the-five-original-public-service-fields
        m5ds-every-released-parked-original-phase-has-an-empty-plan-and-a-real-idle-cursor
        (:instance m5ds-a-legal-old-public-state-supplies-the-entire-physical-tape-port-domain (rx (cadr pins))))
    :in-theory (union-theories '(m5ds-released-owner-and-engine-inputs m5ds-cache-phase-inputs m5ds-idle-cache-contacts member-equal
         (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5ds-launch-has-no-old-completion
 (implies (and (equal (acl2::m5ds-phase pins ref) :launch) (m5ds-released-owner-and-engine-inputs pins rom prior ref))
   (equal (m5d-kv-probe-bit "chip/service/done_Z" prior (cadr pins)) 0))
 :hints (("Goal" :use (m5ds-five-raw-register-views-are-the-five-original-public-service-fields
          m5ds-every-released-parked-original-phase-has-an-empty-plan-and-a-real-idle-cursor
          (:instance m5ds-a-legal-old-public-state-supplies-the-entire-physical-tape-port-domain (rx (cadr pins)))
          (:instance m5d-original-native-tape-read-and-done-use-only-thirteen-named-control-registers (done t) (rx (cadr pins)))
          (:instance m5ds-the-original-completion-control-uses-the-exact-cursor-projection (rx (cadr pins))))
     :in-theory (union-theories '(m5ds-released-owner-and-engine-inputs member-equal (:e booleanp) (:e cdr) (:e car) (:e equal))
           (theory 'minimal-theory)) :do-not-induct t))))
(defthmd m5ds-all-tape-ownership-ports-and-the-literal-source-command-follow-from-old-public-fields
 (implies (and (m5ds-cache-engine-invariant rom prior ref) (m5ds-released-owner-and-engine-inputs pins rom prior ref))
          (m5ds-tape-phase-inputs pins rom prior ref))
 :hints (("Goal" :cases ((member-eq (acl2::m5ds-phase pins ref) '(:reset :clear)) (equal (acl2::m5ds-phase pins ref) :launch)
           (equal (acl2::m5ds-phase pins ref) :run))
     :use (m5ds-nonreset-is-released m5ds-earlier-cache-phase-obligations-off-launch m5ds-launch-has-no-old-completion
        m5ds-original-public-owner-and-legal-state-determine-both-append-and-its-nine-bit-token
        m5ds-the-decoded-completion-wire-matches-m1-on-every-released-service-phase
        (:instance m5ds-a-legal-old-public-state-supplies-the-entire-physical-tape-port-domain (rx (cadr pins))))
    :in-theory (union-theories '(m5ds-tape-phase-inputs m5ds-released-owner-and-engine-inputs m5ds-source-commit
            member-equal (:e equal) (:e car) (:e cdr)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
(defthmd m5ds-original-service-and-routed-cursor-cache-tape-preserve-every-phase-from-old-fields
 (implies (and (m5ds-cursor-cache-and-tape rom prior ref) (m5ds-released-owner-and-engine-inputs pins rom prior ref))
   (m5ds-cursor-cache-and-tape rom (s14-public-native-high prior (car pins) (cadr pins)) (acl2::m5ds-next pins edge rom ref)))
 :hints (("Goal" :cases ((equal (acl2::m5ds-phase pins ref) :launch))
  :use (m5ds-new-model-entry-and-the-original-cursor-cache-advance-from-actual-public-inputs m5ds-earlier-cache-phase-obligations-off-launch
        m5ds-all-tape-ownership-ports-and-the-literal-source-command-follow-from-old-public-fields
        m5ds-nonreset-is-released m5ds-five-raw-register-views-are-the-five-original-public-service-fields
        m5ds-the-original-token-tape-and-model-service-advance-together-through-all-phases m5ds-the-real-cursor-and-cache-follow-every-phase-of-the-original-service-cycle)
  :in-theory (union-theories '(m5ds-cursor-cache-and-tape m5ds-released-owner-and-engine-inputs member-equal (:e car) (:e cdr) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
