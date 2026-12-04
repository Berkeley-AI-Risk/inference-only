(in-package "SV")
(include-book "routed-service-commit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defthmd m5ds-the-decoded-completion-wire-matches-m1-on-every-released-service-phase
 (let ((rx (cadr pins)))
  (implies (and (not (member-eq (acl2::m5ds-phase pins ref) '(:reset :clear)))
       (m5ds-cache-engine-invariant rom prior ref) (m5ds-cache-phase-inputs pins rom prior ref)
       (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-tap-released-mask t)))
   (equal (m5d-kv-probe-bit "chip/service/done_Z" prior rx) (if (m5ds-source-commit pins rom ref) 1 0))))
 :hints (("Goal" :cases ((equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::m5ds-phase pins ref) :launch))
    :use (m5ds-the-original-done-wire-asserts-exactly-when-the-m1-service-commits
        (:instance m5d-original-native-tape-read-and-done-use-only-thirteen-named-control-registers (done t) (rx (cadr pins)))
        (:instance m5ds-the-original-completion-control-uses-the-exact-cursor-projection (rx (cadr pins))))
    :in-theory (union-theories '(m5ds-cache-phase-inputs m5ds-accepted-entry-inputs m5ds-idle-cache-contacts
         m5ds-running-storage-and-health m5d-rkv-healthy-clock m5ds-source-commit member-equal (:e booleanp)
         (:e equal) (:e cdr) (:e car)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun m5ds-clock-inputs-without-completion (pins rom prior ref)
 (let* ((phase (acl2::m5ds-phase pins ref)) (rx (cadr pins)) (tape (acl2::tp-get :tape ref)))
  (and (bitp (car pins)) (bitp rx) (m5ds-cache-phase-inputs pins rom prior ref)
      (or (member-eq phase '(:reset :clear))
        (and (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-tap-released-mask t))
             (m5d-tap-service-write-typed prior rx) (equal (m5d-kv-entry-length prior) (len tape)) (< (len tape) 2048)
             (iff (m5d-tap-command-append-p prior) (equal phase :append))
             (m5ds-packet-argument-input pins prior ref) (m5ds-terminal-winner-input pins rom prior ref))))))
(defthmd m5ds-physical-service-clock-preserves-cursor-and-memory-without-a-completion-hypothesis
 (implies (and (m5ds-cursor-cache-and-tape rom prior ref) (m5ds-clock-inputs-without-completion pins rom prior ref))
   (m5ds-cursor-cache-and-tape rom (s14-public-native-high prior (car pins) (cadr pins)) (acl2::m5ds-next pins edge rom ref)))
 :hints (("Goal" :use (m5ds-the-decoded-completion-wire-matches-m1-on-every-released-service-phase
                        m5ds-one-real-board-clock-preserves-the-original-cursor-cache-and-token-tape)
    :in-theory (union-theories '(m5ds-cursor-cache-and-tape m5ds-clock-inputs-without-completion m5ds-joined-clock-inputs
         m5ds-tape-phase-inputs) (theory 'minimal-theory)) :do-not-induct t)))
(defun m5ds-history-inputs-without-completion (history edge rom physical ref)
 (if (atom history) t
  (let* ((pins (car history)) (high (s14-public-native-high physical (car pins) (cadr pins))) (next (acl2::m5ds-next pins edge rom ref)))
   (and (m5ds-clock-inputs-without-completion pins rom physical ref)
        (m5ds-history-inputs-without-completion (cdr history) (1+ edge) rom high next)))))
(defthmd m5ds-finite-history-of-real-completions-and-fitted-storage
 (implies (and (m5ds-cursor-cache-and-tape rom physical ref) (m5ds-history-inputs-without-completion history edge rom physical ref))
       (m5ds-every-physical-prefix-and-original-state-agree history edge rom physical ref))
 :hints (("Goal" :induct (m5ds-history-inputs-without-completion history edge rom physical ref)
   :in-theory (e/d (m5ds-every-physical-prefix-and-original-state-agree m5ds-history-inputs-without-completion
         m5ds-physical-service-clock-preserves-cursor-and-memory-without-a-completion-hypothesis)
        (m5ds-clock-inputs-without-completion m5ds-cursor-cache-and-tape s14-public-native-high acl2::m5ds-next)))))
(defthmd m5ds-native-reset-cursor-cache-and-tape-history-with-proved-physical-completion
 (let ((initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
  (implies (m5ds-history-inputs-without-completion history 1 rom initial (acl2::tp-reset))
       (m5ds-every-physical-prefix-and-original-state-agree history 1 rom initial (acl2::tp-reset))))
 :hints (("Goal" :use ((:instance m5ds-reset-defines-the-empty-cache-and-tape-for-any-cold-physical-state
                 (physical (s14-public-native-high (s14-native-cold powerup) 0 1)))
      (:instance m5ds-finite-history-of-real-completions-and-fitted-storage
         (physical (s14-public-native-high (s14-native-cold powerup) 0 1)) (ref (acl2::tp-reset)) (edge 1)))
    :in-theory (theory 'minimal-theory))))
