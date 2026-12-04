(in-package "SV")
(include-book "native-reset-snapshot" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "phase-env-shape" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reset-observer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-reset-contact-is-real-probe-when-known
 (implies (and (svex-env-p snapshot)
               (bitp (s14-reset-contact wire snapshot)))
          (equal (s14-probe-bit wire snapshot) (s14-reset-contact wire snapshot)))
 :hints (("Goal" :induct (s14-reset-contact wire snapshot)
          :in-theory (enable s14-known-contact-lookup-is-its-raw-snapshot-entry))))

(defthmd s14-checked-cold-contacts-imply-real-probes
 (implies (and (svex-env-p snapshot) (bitp value)
               (s14-reset-check-contact-list wires value snapshot))
          (s14-probes-are wires value snapshot))
 :hints (("Goal" :induct (s14-reset-check-contact-list wires value snapshot)
          :in-theory (e/d (s14-reset-contact-is-real-probe-when-known)
                          (s14-probe-bit s14-reset-contact)))))

(defthmd s14-checked-probe-from-membership
 (implies (and (member-equal wire group) (s14-probes-are group value snapshot))
          (equal (s14-probe-bit wire snapshot) value))
 :hints (("Goal" :induct (member-equal wire group)
          :in-theory (disable s14-probe-bit))))

(defthmd s14-checked-probes-include-any-subset
 (implies (and (subsetp-equal probes group) (s14-probes-are group value snapshot))
          (s14-probes-are probes value snapshot))
 :hints (("Goal" :induct (subsetp-equal probes group)
           :in-theory (union-theories '(subsetp-equal s14-probes-are endp) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s14-checked-probe-from-membership (wire (car probes)))))))

(defthmd s14-no-engine-issue-on-physically-quiescent-reset
 (implies (and (equal (s14-control-sample :fast pre) 0)
               (equal (s14-control-sample :general pre) 0)
               (equal (s14-control-sample :trained pre) 0)
               (equal (s14-control-sample :divider post) 0)
               (equal (s14-control-sample :root post) 0))
          (equal (s14-observed-issue-classes pre post) nil))
 :hints (("Goal" :in-theory (e/d (s14-observed-issue-classes s14-slow-launch-strobe s14-sampled-strobe)
                                 (s14-control-sample)))))

(defthmd s14-well-formed-single-bit-control-sample
 (implies (and (equal (cadr (assoc-equal name acl2::*s14-native-event-control*)) (list wire))
               (equal (s14-probe-bit wire snapshot) value) (bitp value))
          (equal (s14-control-sample name snapshot) value))
 :hints (("Goal" :in-theory (e/d (s14-control-sample assoc-eq) (s14-probe-bit s14-probe-word)))))

(defun s14-reset-field-conclusions (forms)
 (if (endp forms) nil
  (b* (((list name value sample &) (car forms)))
   (cons `(equal (s14-control-sample ',name ,sample) ,value)
         (s14-reset-field-conclusions (cdr forms))))))
(defun s14-reset-field-instances (forms)
 (if (endp forms) nil
   (b* (((list name value sample group) (car forms))
        (wire (caadr (assoc-equal name acl2::*s14-native-event-control*))))
     (list* `(:instance s14-checked-probe-from-membership
               (wire ',wire) (group ,group) (value ,value) (snapshot ,sample))
            `(:instance s14-well-formed-single-bit-control-sample
                (name ',name) (wire ',wire) (value ,value) (snapshot ,sample))
            (s14-reset-field-instances (cdr forms))))))
(make-event
 (b* ((pre-zero '(:rst :respond :fast :general :trained))
      (forms (append (pairlis$ pre-zero (repeat (len pre-zero) '(0 pre *s14-reset-pre-zero*)))
                     '((:permit 1 pre *s14-reset-pre-one*)
                       (:root 0 post *s14-reset-post-zero*)
                       (:divider 0 post *s14-reset-post-zero*)
                       (:uart 1 post *s14-reset-post-one*)))))
   (value
    `(defthmd s14-native-reset-fields-are-the-required-observer-bits
      (implies (and (s14-probes-are *s14-reset-pre-zero* 0 pre)
                    (s14-probes-are *s14-reset-pre-one* 1 pre)
                    (s14-probes-are *s14-reset-post-zero* 0 post)
                    (s14-probes-are *s14-reset-post-one* 1 post))
        (and . ,(s14-reset-field-conclusions forms)))
      :hints (("Goal" :use ,(s14-reset-field-instances forms)
         :in-theory (union-theories '((:e member-equal) (:e assoc-equal) (:e car) (:e cdr) (:e bitp))
                      (theory 'minimal-theory))))))))

(defthmd s14-reset-probes-imply-the-authenticated-record
 (implies (and (s14-probes-are *s14-reset-pre-zero* 0 pre)
               (s14-probes-are *s14-reset-pre-one* 1 pre)
               (s14-probes-are *s14-reset-post-zero* 0 post)
               (s14-probes-are *s14-reset-post-one* 1 post))
   (equal (s14-observe-verified-board-edge pre post edge ghost)
          (list '(((:uart-tx . 1)) ((:reset))) nil)))
 :hints (("Goal"
   :use (s14-authenticated-reset-record
         s14-native-reset-fields-are-the-required-observer-bits
         s14-no-engine-issue-on-physically-quiescent-reset
         (:instance s14-checked-probes-include-any-subset
            (probes (s14-row-enable-probes acl2::*s14-native-event-lanes*))
            (group *s14-reset-pre-zero*) (value 0) (snapshot pre))
         (:instance s14-checked-probes-include-any-subset
            (probes (s14-strobe-probes-in-order *s14-physical-strobe-fields*))
            (group *s14-reset-pre-zero*) (value 0) (snapshot pre))
         (:instance s14-no-terminal-alias-errors-when-all-pre-strobes-off
            (fields *s14-physical-strobe-fields*))
         (:instance s14-all-off-lanes-are-absent (lanes acl2::*s14-native-event-lanes*) (n 0) (writep nil))
         (:instance s14-all-off-lanes-are-absent (lanes acl2::*s14-native-event-lanes*) (n 0) (writep t)))
   :in-theory (union-theories '((:e s14-row-enable-probes) (:e s14-strobe-probes-in-order)
                 (:e s14-pre-edge-strobe-probes-present) (:e subsetp-equal))
                (theory 'minimal-theory)))))

(defthmd s14-physical-reset-sampling-emits-the-authenticated-record
 (let* ((samples (s14-native-contact-snapshots powerup '(0 1)))
        (pre (car samples)) (post (cadr samples)))
   (equal (s14-observe-verified-board-edge pre post edge ghost)
          (list '(((:uart-tx . 1)) ((:reset))) nil)))
 :hints (("Goal"
    :use (s14-arbitrary-cold-physical-reset-has-all-checked-bits
          (:instance s14-native-contact-snapshots-are-environments (pins '(0 1)))
          (:instance s14-reset-probes-imply-the-authenticated-record
                     (pre (car (s14-native-contact-snapshots powerup '(0 1))))
                     (post (cadr (s14-native-contact-snapshots powerup '(0 1)))))
          (:instance s14-checked-cold-contacts-imply-real-probes
                     (wires *s14-reset-pre-zero*) (value 0)
                     (snapshot (car (s14-native-contact-snapshots powerup '(0 1)))))
          (:instance s14-checked-cold-contacts-imply-real-probes
                     (wires *s14-reset-pre-one*) (value 1)
                     (snapshot (car (s14-native-contact-snapshots powerup '(0 1)))))
          (:instance s14-checked-cold-contacts-imply-real-probes
                     (wires *s14-reset-post-zero*) (value 0)
                     (snapshot (cadr (s14-native-contact-snapshots powerup '(0 1)))))
          (:instance s14-checked-cold-contacts-imply-real-probes
                     (wires *s14-reset-post-one*) (value 1)
                     (snapshot (cadr (s14-native-contact-snapshots powerup '(0 1))))))
    :in-theory (union-theories '(s14-reset-all-checked (:e bitp)) (theory 'minimal-theory)))))
