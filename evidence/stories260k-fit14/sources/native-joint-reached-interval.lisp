; A released running clock qualifies as an arithmetic sample before ISSUE data.
(in-package "SV")

(include-book "native-joint-running-numerical" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-arithmetic-controls" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-half-low-arithmetic-contacts-are-the-observed-pre-sample
   (equal (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))
          (s14-public-native-pre prior 1 rx))
   :hints (("Goal"
     :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
          s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-the-live-running-pin-qualifies-the-intake-interval-before-testing-data
  (implies (and (bitp rx)
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                (s14-native-cursor-status-state-known prior)
                (s14-native-exp-latches-binary-p 8 prior))
    (s14-reached-arithmetic-interval-p prior (list rx)))
  :hints (("Goal"
    :use ((:instance s14-aligned-original-running-clock-has-released-physical-permit
             (pins (list 1 rx)))
          (:instance s14-running-cursor-mask-follows-from-native-control-and-status (rst 1))
          (:instance s14-full-arithmetic-cursor-demand-follows-from-sampled-control-and-physical-exp-latches
             (rst 1)))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment m5d-vg-uncancelled
          s14-half-low-arithmetic-contacts-are-the-observed-pre-sample s14-reached-arithmetic-interval-p
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e endp) (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
