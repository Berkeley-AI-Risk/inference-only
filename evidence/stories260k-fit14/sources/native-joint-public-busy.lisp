(in-package "SV")
(include-book "native-uart-storage-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-owner-reset" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register
  (equal (car (s14-fitted-public-mode prior)) (car (m5d-vg-cursor-view prior)))
  :hints (("Goal"
    :expand ((s14-public-read-fields *m5d-vg-cursor-fields* prior))
    :in-theory (union-theories '(s14-fitted-public-mode s14-physical-owner-field
                  m5d-vg-cursor-view (:e s14-public-mode-location)
                  (:e s14-public-control-word) (:e s14-public-previous-term)
                  (:e car) (:e cdr) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-a-reached-live-cursor-supplies-its-own-original-public-busy-bit
  (implies (and (m5ds-cache-engine-invariant rom prior ref) (acl2::tp-get :plan ref))
    (equal (car (s14-fitted-public-mode prior)) 1))
  :hints (("Goal"
    :use (s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register)
    :in-theory (union-theories '(m5ds-cache-engine-invariant m5d-active-state-p
                  m5d-canonical-running car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-physical-reset-establishes-the-original-busy-and-tape-length
  (implies (bitp rx)
    (s14-fitted-old-busy-and-length-match (s14-public-native-high prior 0 rx)
                                          (acl2::tp-reset)))
  :hints (("Goal"
    :use ((:instance s14-physical-owner-mode-is-empty-after-qualified-reset (old prior)))
    :in-theory (union-theories '(s14-fitted-old-busy-and-length-match s14-reset-state-actual
             s14-public-native-high s14-native-observed-rise
             (:e acl2::tp-reset) (:e acl2::tp-get) (:e len) (:e car) (:e cdr)
             car-cons cdr-cons)
            (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
