; On ordinary running ages the actual permit and binary controls suffice.
; Arithmetic result and busy checks remain at issue and slow retirement.
(in-package "SV")

(include-book "native-aligned-running-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-health-quiet" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-cursor-known-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-read-cycles" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-actual-uncancelled-cursor-reads-the-same-physical-permit
   (equal (m5d-vg-uncancelled prior rx)
          (equal (svex-env-lookup "chip/service/n216_7"
                    (s14-public-native-pre prior 1 rx))
                 1))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-uncancelled s14-public-native-pre
          s14-native-observed-rise s14-half-clock-has-pair-shape mv-nth (:e mv-nth)
          (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-ordinary-running-age-is-healthy-from-the-actual-binary-status
  (let ((rx (cadr pins)) (age (nth 3 (m5d-vg-cursor-view prior))))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-cursor-status-state-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (not (equal age 2))
                  (not (equal age 127)))
      (m5d-rkv-healthy-clock prior rx)))
  :hints (("Goal"
    :use (s14-aligned-original-running-clock-has-released-physical-permit
          (:instance s14-the-fitted-cursor-is-arithmetically-healthy-away-from-issue-and-slow-retirement
            (rx (cadr pins)))
          (:instance s14-running-cursor-mask-follows-from-native-control-and-status
            (rst 1) (rx (cadr pins)))
          (:instance s14-full-arithmetic-cursor-demand-follows-from-sampled-control-and-physical-exp-latches
            (rst 1) (rx (cadr pins)))
          (:instance s14-actual-uncancelled-cursor-reads-the-same-physical-permit (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment m5d-rkv-healthy-clock
          (:e equal) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
