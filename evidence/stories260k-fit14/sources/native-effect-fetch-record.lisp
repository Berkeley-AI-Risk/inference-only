(in-package "SV")
(include-book "native-effect-outside-issue" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-effect-real-fetch-roles (pre)
 (let ((pc (s14-control-sample :pc pre))) (cadr (and (natp pc) (nth pc *s14-native-observer-roles*)))))
(defun s14-effect-real-fetch-rows (pre post)
 (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 nil pre post))
(defun s14-effect-real-ordered-fetches (pre post)
 (s14-order-physical-reads (s14-effect-real-fetch-roles pre) (s14-effect-real-fetch-rows pre post)))
(defthmd s14-effect-authentication-preserves-all-real-read-rows
 (equal (s14-authenticate-native-issues (s14-lane-events :read owner rows) nil pre post)
        (s14-lane-events :read owner rows))
 :hints (("Goal" :induct (len rows)
  :in-theory (union-theories '(s14-authenticate-native-issues s14-lane-events (:induction len)
     endp (:e endp) car-cons cdr-cons) (theory 'minimal-theory)))))
(local (defthm s14-fetch-no-row-produces-no-event-of-either-kind
 (equal (s14-lane-events kind owner nil) nil)
 :hints (("Goal" :in-theory (enable s14-lane-events)))))
(local (defthm s14-fetch-trim-empty-suffix-of-arbitrary-port-reads
 (equal (append (s14-lane-events kind owner rows) nil) (s14-lane-events kind owner rows))
 :hints (("Goal" :induct (len rows) :in-theory (enable s14-lane-events)))))
(local (defthm s14-fetch-active-native-rows-are-an-alist
 (alistp (s14-active-physical-rows lanes idx wr pre post))
 :hints (("Goal" :induct (s14-active-physical-rows lanes idx wr pre post)
  :in-theory (e/d (s14-active-physical-rows alistp) (s14-probe-bit s14-lane-address s14-lane-word))))))
(defthmd s14-only-clocked-source-reads-determine-the-whole-ordinary-fetch-record
 (let* ((ordered (s14-effect-real-ordered-fetches pre post)) (record (s14-physical-record pre post edge ghost)))
  (implies (and (equal (s14-control-sample :rst pre) 1) (equal (s14-control-sample :permit pre) 1)
       (equal (s14-control-sample :busy pre) 1) (equal (s14-control-sample :done pre) 0)
       (not (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post))
       (s14-effect-physical-issue-off pre post))
   (and (equal (cadar record) (s14-lane-events :read (car ghost) ordered))
        (equal (cadr record) (list (car ghost) (append (if (eql (s14-control-sample :age pre) 0) nil (cadr ghost))
                                               (s14-address-history ordered)))))))
 :hints (("Goal" :use (s14-effect-no-active-issue-port-suppresses-exactly-the-engine-events)
   :in-theory (union-theories '(s14-physical-record s14-observe-verified-board-edge s14-observe-board-edge
       s14-effect-real-ordered-fetches s14-effect-real-fetch-roles s14-effect-real-fetch-rows
       s14-effect-authentication-preserves-all-real-read-rows s14-fetch-no-row-produces-no-event-of-either-kind
       s14-fetch-trim-empty-suffix-of-arbitrary-port-reads (:e s14-except-bank) (:e s14-only-bank)
       s14-no-enabled-row-records-no-read (:e s14-probe-issue-events) s14-probe-issue-events
       endp (:e endp) binary-append mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-entire-read-record-honors-original-v2-multiplicity-for-every-claimed-fitted-bank
 (let* ((roles (s14-effect-real-fetch-roles pre)) (rows (s14-effect-real-fetch-rows pre post))
        (expected (s14-read-operand-events roles rows (car ghost))) (record (s14-physical-record pre post edge ghost)))
  (implies (and (equal (s14-control-sample :rst pre) 1) (equal (s14-control-sample :permit pre) 1)
       (equal (s14-control-sample :busy pre) 1) (equal (s14-control-sample :done pre) 0)
       (not (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post))
       (s14-effect-physical-issue-off pre post) (no-duplicatesp-equal (strip-cars rows))
       (no-duplicatesp-equal (s14-lane-events :read (car ghost) rows)) (not (s14-unclaimed-read-rows roles rows)))
   (acl2::tp-v2-effects-okp expected (cadar record))))
 :hints (("Goal" :use (s14-only-clocked-source-reads-determine-the-whole-ordinary-fetch-record
        (:instance s14-ordered-enabled-native-lanes-satisfy-the-v2-operand-read-order
         (roles (s14-effect-real-fetch-roles pre)) (rows (s14-effect-real-fetch-rows pre post)) (owner (car ghost))))
       :in-theory (union-theories '(s14-effect-real-ordered-fetches s14-effect-real-fetch-rows s14-fetch-active-native-rows-are-an-alist) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
