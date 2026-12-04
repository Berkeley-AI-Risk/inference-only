(in-package "SV")
(include-book "routed-service-running" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-service-tape-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun m5ds-idle-cache-contacts (prior rx)
 (and (bitp rx) (equal (car (m5d-vg-cursor-view prior)) 0) (m5d-rkv-idle-typing prior rx)))
(defun m5ds-accepted-entry-inputs (prior rx ref)
 (let ((cached (m5d-kv-entry-cached prior)) (length (m5d-kv-entry-length prior)))
  (and (m5ds-idle-cache-contacts prior rx) (equal (nth 1 (m5d-vg-cursor-view prior)) 0)
    (m5d-kv-entry-busy-rise prior rx) (m5d-kv-entry-typing prior rx)
    (equal cached (nfix (acl2::tp-get :cached ref))) (equal length (len (acl2::tp-get :tape ref)))
    (unsigned-byte-p 7 cached) (< cached length))))
(defun m5ds-cache-phase-inputs (pins rom prior ref)
 (case (acl2::m5ds-phase pins ref)
  ((:reset :clear) t)
  (:run (m5ds-running-storage-and-health rom prior ref (cadr pins)))
  (:launch (m5ds-accepted-entry-inputs prior (cadr pins) ref))
  (otherwise (and (not (acl2::tp-get :plan ref)) (m5ds-idle-cache-contacts prior (cadr pins))))))
(local (defthmd m5ds-serial-projection-does-not-change-the-native-cache-comparison
 (equal (m5ds-cache-engine-invariant rom prior (acl2::m5ds-serial-prepared rx ref)) (m5ds-cache-engine-invariant rom prior ref))
 :hints (("Goal" :in-theory (union-theories '(m5ds-cache-engine-invariant acl2::m5ds-serial-preparation-preserves-original-engine-registers
    acl2::m5ds-serial-preparation-preserves-the-complete-live-engine-condition (:e member-equal)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-serial-projection-does-not-change-the-two-physical-store-inputs
 (equal (m5ds-running-storage-and-health rom prior (acl2::m5ds-serial-prepared serial ref) rx)
        (m5ds-running-storage-and-health rom prior ref rx))
 :hints (("Goal" :in-theory (union-theories '(m5ds-running-storage-and-health acl2::m5ds-serial-preparation-preserves-original-engine-registers
                       (:e member-equal)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-running-original-cycle-preserves-the-cache-and-compute-relation
 (implies (and (equal (acl2::m5ds-phase pins ref) :run) (m5ds-cache-engine-invariant rom prior ref)
                 (m5ds-running-storage-and-health rom prior ref (cadr pins)))
   (m5ds-cache-engine-invariant rom (s14-public-native-high prior 1 (cadr pins)) (acl2::m5ds-next pins edge rom ref)))
 :hints (("Goal" :use ((:instance m5ds-real-running-and-retiring-clock-preserves-the-physical-cache-and-model-cursor
         (ref (acl2::m5ds-serial-prepared (cadr pins) ref)) (rx (cadr pins)))
        (:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
        (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(m5ds-serial-projection-does-not-change-the-native-cache-comparison
        m5ds-serial-projection-does-not-change-the-two-physical-store-inputs acl2::m5ds-serial-preparation-preserves-original-engine-registers
        (:e member-equal)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-plan-of-ref-cursor (equal (car (acl2::m5d-reference-cursor ref)) (acl2::tp-get :plan ref))
 :hints (("Goal" :in-theory (enable acl2::m5d-reference-cursor)))))
(local (defthmd m5ds-legal-entry-has-position-bound
 (implies (and (unsigned-byte-p 7 cached) (integerp length) (< 0 length) (<= length 128) (< cached length))
   (and (natp cached) (unsigned-byte-p 7 (1- length)) (<= cached (1- length))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p)))))
(local (defthmd m5ds-entry-logical-cursor
 (implies (and (unsigned-byte-p 7 cached) (integerp length) (< 0 length) (<= length 128) (< cached length))
  (equal (acl2::m5d-logical-cursor (list 1 0 0 0 0 0 0 0 cached (1- length)))
         (list (acl2::tp-plan cached (- length cached)) 0 0)))
 :hints (("Goal" :use (m5ds-legal-entry-has-position-bound
     (:instance acl2::m5d-entry-is-precisely-the-requested-tp-plan (acl2::pos cached) (acl2::limit (1- length))))
    :in-theory (e/d (unsigned-byte-p) (acl2::m5d-logical-cursor acl2::tp-plan)) :do-not-induct t))))
(local (defthmd m5ds-accepted-cycle-preserves-the-cold-cache-and-enters-the-source-engine
 (let ((rx (cadr pins)) (next (acl2::m5ds-next pins edge rom ref)))
  (implies (and (equal (acl2::m5ds-phase pins ref) :launch) (m5ds-accepted-entry-inputs prior rx ref)
        (m5ds-cache-engine-invariant rom prior ref))
    (m5ds-cache-engine-invariant rom (s14-public-native-high prior 1 rx) next)))
 :hints (("Goal" :use ((:instance acl2::m5ds-phase-launch-or-append-is-idle (acl2::pins pins) (acl2::s ref))
    (:instance acl2::m5ds-phase-launch-has-admitted-length (acl2::pins pins) (acl2::s ref))
    (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage (acl2::pins pins) (acl2::s ref) (acl2::rom rom) (acl2::edge edge))
    (:instance acl2::m5d-generated-plan-contains-only-live-blocks (acl2::pos (nfix (acl2::tp-get :cached ref)))
      (acl2::n (- (len (acl2::tp-get :tape ref)) (nfix (acl2::tp-get :cached ref)))))
    (:instance m5ds-entry-logical-cursor (cached (m5d-kv-entry-cached prior)) (length (m5d-kv-entry-length prior)))
    (:instance m5ds-plan-of-ref-cursor (ref (acl2::m5ds-next pins edge rom ref)))
    (:instance m5d-accepted-physical-step-enters-the-exact-cached-range-and-preserves-all-prior-words (rx (cadr pins)) (ram (acl2::tp-get :ram ref))))
   :in-theory (union-theories '(m5ds-accepted-entry-inputs m5ds-idle-cache-contacts m5ds-cache-engine-invariant
      m5d-active-state-p m5d-canonical-running nth (:e member-equal) member-equal (:e car) (:e cdr) (:e equal)
      (:t len) car-cons cdr-cons (:e zp) (:e binary-+) acl2::fold-consts-in-+)
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5ds-phase-reset-determines-release
 (implies (not (equal (acl2::m5ds-phase pins ref) :reset)) (equal (car pins) 1))
 :hints (("Goal" :in-theory (e/d (acl2::m5ds-phase) (acl2::tp-get acl2::m5ds-frame acl2::tp-kind acl2::tp-token)) :do-not-induct t))))
(defthmd m5ds-the-real-cursor-and-cache-follow-every-phase-of-the-original-service-cycle
 (implies (and (m5ds-cache-engine-invariant rom prior ref) (m5ds-cache-phase-inputs pins rom prior ref))
    (m5ds-cache-engine-invariant rom (s14-public-native-high prior (car pins) (cadr pins)) (acl2::m5ds-next pins edge rom ref)))
 :hints (("Goal" :cases ((member-eq (acl2::m5ds-phase pins ref) '(:reset :clear)) (equal (acl2::m5ds-phase pins ref) :run)
                         (equal (acl2::m5ds-phase pins ref) :launch))
    :use (m5ds-phase-reset-determines-release m5ds-running-original-cycle-preserves-the-cache-and-compute-relation
          m5ds-accepted-cycle-preserves-the-cold-cache-and-enters-the-source-engine
       (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
                   (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
       (:instance m5d-native-cache-after-clear-has-an-empty-valid-prefix-for-any-physical-state
          (physical (s14-public-native-high prior (car pins) (cadr pins))) (ram nil))
       (:instance m5d-physical-idle-edges-preserve-the-valid-native-cache-for-the-next-cached-step (rx (cadr pins))
             (f (* 320 (nfix (acl2::tp-get :cached ref)))) (new-f (* 320 (nfix (acl2::tp-get :cached ref)))) (ram (acl2::tp-get :ram ref))))
    :in-theory (union-theories '(m5ds-cache-phase-inputs m5ds-cache-engine-invariant m5ds-idle-cache-contacts
       m5ds-phase-reset-determines-release
       member-equal (:e equal) (:e car) (:e cdr) (:e nfix) (:e binary-*) (:e member-equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

