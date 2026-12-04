(in-package "SV")
(include-book "native-effect-retire-gates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-retire-read-locations
 (equal (s14-captured-reads-at-mask lanes idx mask pre post)
        (s14-effect-sample-port-locations (s14-effect-selected-port-locations lanes idx mask nil) nil pre post))
 :hints (("Goal" :induct (s14-captured-reads-at-mask lanes idx mask pre post)
     :in-theory (union-theories '(s14-captured-reads-at-mask s14-effect-selected-port-locations
        s14-effect-sample-port-locations endp car-cons cdr-cons (:e s14-effect-sample-port-locations))
       (theory 'minimal-theory))))))
(local (defthmd s14-retire-write-locations
 (equal (s14-effect-written-rows-at-mask lanes idx mask pre)
        (s14-effect-sample-port-locations (s14-effect-selected-port-locations lanes idx mask t) t pre post))
 :hints (("Goal" :induct (s14-effect-written-rows-at-mask lanes idx mask pre)
     :in-theory (union-theories '(s14-effect-written-rows-at-mask s14-effect-selected-port-locations
        s14-effect-sample-port-locations endp car-cons cdr-cons (:e s14-effect-sample-port-locations))
       (theory 'minimal-theory))))))
(defund s14-retired-best-row (pre)
 (let ((lane (nth 7 acl2::*s14-native-event-lanes*)))
  (list :best 7 (s14-lane-address lane t pre) (s14-lane-word lane t pre))))
(defund s14-retired-best-event (pre owner)
 (let ((lane (nth 7 acl2::*s14-native-event-lanes*)))
  (list :write owner (s14-lane-address lane t pre) (s14-lane-word lane t pre))))
(defthmd s14-retire-observed-active-rows-are-only-best-and-tape
 (implies (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre) *s14-effect-retire-mask*)
   (and (equal (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 nil pre post) nil)
        (equal (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post)
               (list (s14-retired-best-row pre) (s14-effect-tape-row pre)))))
 :hints (("Goal"
      :use ((:instance s14-captured-read-rows-are-exactly-the-sampled-port-read-events
                          (lanes acl2::*s14-native-event-lanes*) (idx 0))
            (:instance s14-effect-actual-write-rows-come-from-all-physical-storage-strobes
                          (lanes acl2::*s14-native-event-lanes*) (idx 0))
            (:instance s14-retire-read-locations (lanes acl2::*s14-native-event-lanes*) (idx 0) (mask *s14-effect-retire-mask*))
            (:instance s14-retire-write-locations (lanes acl2::*s14-native-event-lanes*) (idx 0) (mask *s14-effect-retire-mask*)))
      :in-theory (union-theories '((:e s14-effect-selected-port-locations) s14-effect-sample-port-locations
         s14-retired-best-row s14-effect-tape-row (:e nth) (:e car) (:e cdr) (:e endp) (:e nfix) (:e natp)
         (:e ash) (:e logbitp) (:e logtail) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-retire-raw-bank-events
 (implies (equal rows (list (s14-retired-best-row pre) (s14-effect-tape-row pre)))
   (and (equal (s14-lane-events :write owner (s14-except-bank :tape rows)) (list (s14-retired-best-event pre owner)))
        (consp (s14-only-bank :tape rows))
        (equal (s14-lane-events :write owner (s14-only-bank :tape rows)) (list (s14-effect-observed-tape-event owner pre)))))
 :hints (("Goal" :in-theory (union-theories '(s14-retired-best-row s14-effect-tape-row s14-retired-best-event s14-effect-observed-tape-event
       s14-only-bank s14-except-bank s14-lane-events nth endp (:e nth) (:e endp) (:e zp) (:e binary-+)
       (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-retire-empty-source-is-empty
 (equal (s14-order-physical-reads roles nil) nil)
 :hints (("Goal" :induct (len roles) :in-theory (enable s14-order-physical-reads)))))
(defund s14-retire-observed-events (pre owner)
 (list (s14-retired-best-event pre owner) (list :read owner '(:winner) (s14-control-sample :winner pre))
                   (s14-effect-observed-tape-event owner pre)))
(local (defthmd s14-retire-authentication-preserves-the-three-measured-events
 (equal (s14-authenticate-native-issues (s14-retire-observed-events pre owner) nil pre post)
        (s14-retire-observed-events pre owner))
 :hints (("Goal" :in-theory (union-theories '(s14-retire-observed-events s14-retired-best-event s14-effect-observed-tape-event
     s14-authenticate-native-issues endp (:e endp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
     :do-not-induct t))))
(local (defthmd s14-retire-raw-record-from-real-contacts
 (let ((record (s14-physical-record pre post edge ghost)))
  (implies (and (equal (s14-control-sample :rst pre) 1) (equal (s14-control-sample :permit pre) 1)
      (equal (s14-control-sample :done pre) 1) (not (s14-observed-issue-classes pre post))
      (not (s14-check-terminal-aliases *s14-physical-strobe-fields* pre post))
      (not (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 nil pre post))
      (equal (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post)
               (list (s14-retired-best-row pre) (s14-effect-tape-row pre))))
     (and (equal (cadar record) (s14-retire-observed-events pre (car ghost))) (equal (cadr record) nil))))
 :hints (("Goal" :use ((:instance s14-retire-raw-bank-events
    (rows (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post)) (owner (car ghost)))
         (:instance s14-retire-authentication-preserves-the-three-measured-events (owner (car ghost))))
    :in-theory (union-theories '(s14-physical-record s14-observe-verified-board-edge s14-observe-board-edge s14-retire-observed-events
       s14-retire-empty-source-is-empty s14-lane-events s14-probe-issue-events endp binary-append
       mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e endp) (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-retire-three-actual-ordered-events-and-owner-release
 (let ((record (s14-physical-record pre post edge ghost)))
  (implies (and (equal (s14-control-sample :rst pre) 1) (equal (s14-control-sample :permit pre) 1)
          (equal (s14-control-sample :done pre) 1) (s14-effect-physical-issue-off pre post)
          (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre) *s14-effect-retire-mask*))
     (and (equal (cadar record) (s14-retire-observed-events pre (car ghost))) (equal (cadr record) nil))))
 :hints (("Goal" :use (s14-retire-raw-record-from-real-contacts s14-retire-observed-active-rows-are-only-best-and-tape
       s14-effect-no-active-issue-port-suppresses-exactly-the-engine-events)
    :in-theory (theory 'minimal-theory) :do-not-induct t)))
