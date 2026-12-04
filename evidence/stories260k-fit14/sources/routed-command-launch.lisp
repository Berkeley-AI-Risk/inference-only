(in-package "SV")
(include-book "routed-command-cache-range" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defthmd m5ds-raw-cursor-busy-is-the-same-physical-owner-bit
 (equal (car (m5d-vg-cursor-view prior)) (m5d-kv-entry-count "busy_Z" 1 prior))
 :hints (("Goal" :use (m5ds-raw-busy-serializer-length-and-cache-are-the-original-public-ownership-words)
   :expand ((s14-public-read-fields *m5d-vg-cursor-fields* prior))
   :in-theory (union-theories '(m5d-vg-cursor-view s14-physical-owner-field s14-public-control-word s14-public-previous-term
      (:e s14-public-mode-location) (:e cdr) (:e car) (:e endp) (:e consp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not-induct t)))
(local (defthmd m5ds-mode-active-excludes-sending
 (implies (and (s14-mode-valid mode) (equal (car mode) 1)) (equal (cadr mode) 0))
 :hints (("Goal" :in-theory (enable s14-mode-valid)))))
(local (defthmd m5ds-old-model-cannot-send-and-run-together
 (implies (and (s14-native-legal-control-statep prior) (m5ds-five-previous-owner-fields prior ref) (acl2::tp-get :tx ref))
          (not (acl2::tp-get :plan ref)))
 :hints (("Goal" :use ((:instance m5ds-mode-active-excludes-sending (mode (s14-fitted-public-mode prior))))
    :in-theory (union-theories '(s14-native-legal-control-statep s14-fitted-public-mode
      m5ds-five-previous-owner-fields m5ds-raw-busy-serializer-length-and-cache-are-the-original-public-ownership-words
      car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd m5ds-every-released-parked-original-phase-has-an-empty-plan-and-a-real-idle-cursor
 (implies (and (s14-native-legal-control-statep prior) (m5ds-five-previous-owner-fields prior ref)
               (not (member-eq (acl2::m5ds-phase pins ref) '(:reset :clear :run))))
     (and (not (acl2::tp-get :plan ref)) (equal (car (m5d-vg-cursor-view prior)) 0)))
 :hints (("Goal" :use (m5ds-old-model-cannot-send-and-run-together)
   :in-theory (union-theories '(m5ds-five-previous-owner-fields m5ds-raw-cursor-busy-is-the-same-physical-owner-bit
      acl2::m5ds-phase member-equal (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5ds-loaded-first-and-last-range
 (implies (and (integerp length) (< 0 length) (<= length 128) (unsigned-byte-p 7 cached) (< cached length))
  (and (unsigned-byte-p 7 (1- length)) (equal (loghead 7 (1- length)) (1- length)) (<= cached (1- length))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p)))))
(defthmd m5ds-physical-accepted-original-command-establishes-the-cursor-and-keeps-the-cached-words
 (let* ((rx (cadr pins)) (high (s14-public-native-high prior 1 rx)) (cursor (m5d-vg-cursor-view high))
        (length (m5d-kv-entry-length prior)) (cached (m5d-kv-entry-cached prior)) (f (* 320 cached)))
  (implies (and (bitp rx) (equal (car pins) 1) (s14-native-legal-control-statep prior)
           (m5ds-five-previous-owner-fields prior ref) (m5ds-old-public-cache-agreement prior ref)
           (equal (acl2::m5ds-phase pins ref) :launch) (equal (nth 1 (m5d-vg-cursor-view prior)) 0)
           (m5d-rkv-valid-prefix f prior ram))
    (and (equal cursor (list 1 0 0 0 0 0 0 0 cached (1- length))) (s14-progress-domain cursor)
       (equal (acl2::m5d-ordinal-at-clock cursor) f) (m5d-rkv-valid-prefix f high ram))))
 :hints (("Goal" :use (m5ds-m1-step-loads-all-ten-actual-cursor-fields-without-any-arithmetic-status-precondition
     m5ds-every-released-parked-original-phase-has-an-empty-plan-and-a-real-idle-cursor
     m5ds-actual-launch-is-in-the-exact-cached-range-of-the-old-service
     (:instance m5ds-a-legal-old-public-state-supplies-the-entire-physical-tape-port-domain (rx (cadr pins)))
     (:instance m5ds-loaded-first-and-last-range (length (m5d-kv-entry-length prior)) (cached (m5d-kv-entry-cached prior)))
     (:instance s14-accepted-range-enters-progress-domain (first (m5d-kv-entry-cached prior)) (limit (1- (m5d-kv-entry-length prior))))
     (:instance acl2::m5d-cache-frontier-is-zero-effort-at-cached-entry (acl2::first (m5d-kv-entry-cached prior)) (acl2::limit (1- (m5d-kv-entry-length prior))))
     (:instance m5d-physical-idle-edges-preserve-the-valid-native-cache-for-the-next-cached-step
       (rx (cadr pins)) (f (* 320 (m5d-kv-entry-cached prior))) (new-f (* 320 (m5d-kv-entry-cached prior)))))
   :in-theory (union-theories '(member-equal (:e equal) (:e member-equal) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not-induct t)))
