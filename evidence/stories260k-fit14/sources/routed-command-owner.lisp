(in-package "SV")
(include-book "routed-command-append" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd m5ds-owner-limited-projection
 (implies (member-equal width '(1 7 8))
  (equal (svex-eval (s14-public-limit-term width rhs) env) (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5ds-owner-svar-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(defthmd m5ds-raw-busy-serializer-length-and-cache-are-the-original-public-ownership-words
 (and (equal (s14-physical-owner-field :busy prior) (m5d-kv-entry-count "busy_Z" 1 prior))
      (equal (s14-physical-owner-field :sending prior) (m5d-kv-entry-count "sending" 1 prior))
      (equal (s14-physical-owner-field :length prior) (m5d-kv-entry-length prior))
      (equal (s14-physical-owner-field :cached prior) (m5d-kv-entry-cached prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-physical-owner-field s14-public-control-word m5ds-owner-limited-projection
       m5ds-owner-svar-projection m5d-kv-entry-count m5d-kv-entry-length m5d-kv-entry-cached (:e s14-public-mode-location)
       (:e car) (:e cdr) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5ds-first-state-word-of-stated-fields
 (implies (and (consp rows) (svar-p (caar rows)))
  (equal (car (s14-public-state-view rows prior)) (svex-eval (s14-public-control-word (car rows) :old) prior)))
 :hints (("Goal" :expand ((s14-public-terms-of-fields rows :old))
    :in-theory (e/d (s14-public-state-view svex-alist-eval strip-cdrs) (s14-public-control-word svex-eval s14-public-terms-of-fields))
    :do-not-induct t))))
(local (defthmd m5ds-transmitter-active-is-the-original-one-bit-register
 (equal (caar (s14-fitted-transmitter-view prior)) (m5d-kv-entry-count "sending" 1 prior))
 :hints (("Goal" :use ((:instance m5ds-first-state-word-of-stated-fields (rows *s14-public-serializer-state*)))
    :in-theory (union-theories '(s14-fitted-transmitter-view s14-public-control-word m5d-kv-entry-count
      m5ds-owner-limited-projection m5ds-owner-svar-projection (:e car) (:e cdr) (:e svar-p)
      (:e member-equal) (:e equal) (:e consp) car-cons) (theory 'minimal-theory)) :do-not-induct t))))
(defund m5ds-old-public-owner-agreement (prior ref)
 (let ((front (s14-front-view (s14-native-front-view prior))) (mode (s14-fitted-public-mode prior)))
   (and (equal (nth 6 (car front)) (nth 6 (acl2::tp-get :rx ref)))
        (equal (cadr front) (acl2::tp-get :partial ref))
        (equal (car mode) (if (acl2::tp-get :plan ref) 1 0))
        (equal (caddr mode) (len (acl2::tp-get :tape ref)))
        (equal (caar (s14-fitted-transmitter-view prior)) (if (acl2::tp-get :tx ref) 1 0)))))
(defthmd m5ds-five-raw-register-views-are-the-five-original-public-service-fields
 (equal (m5ds-five-previous-owner-fields prior ref) (m5ds-old-public-owner-agreement prior ref))
 :hints (("Goal" :in-theory (union-theories '(m5ds-five-previous-owner-fields m5ds-old-public-owner-agreement
       s14-front-view s14-native-front-view s14-decoded-prefix s14-fitted-public-mode
       m5ds-transmitter-active-is-the-original-one-bit-register m5ds-raw-busy-serializer-length-and-cache-are-the-original-public-ownership-words
       m5ds-original-parser-bits-are-the-five-decoder-words m5ds-native-receiver-publishes-the-old-valid-bit-and-byte
       car-cons cdr-cons nth (:e zp) (:e binary-+)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5ds-original-public-owner-and-legal-state-determine-both-append-and-its-nine-bit-token
 (implies (and (equal (car pins) 1) (s14-native-legal-control-statep prior) (m5ds-old-public-owner-agreement prior ref))
  (and (iff (m5d-tap-command-append-p prior) (equal (acl2::m5ds-phase pins ref) :append))
       (m5ds-packet-argument-input pins prior ref) (equal (m5d-kv-entry-length prior) (len (acl2::tp-get :tape ref)))))
 :hints (("Goal" :use (m5ds-five-raw-register-views-are-the-five-original-public-service-fields
       m5ds-true-old-parser-words-determine-exact-m1-append-and-argument)
     :in-theory (union-theories '(m5ds-five-previous-owner-fields) (theory 'minimal-theory)) :do-not-induct t)))
