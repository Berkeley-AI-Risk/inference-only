(in-package "SV")
(include-book "native-effect-issue-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-store-board" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-issue-native-address-domain (pc pre)
 (let ((i (s14-control-sample :i pre)) (j (s14-control-sample :j pre)) (k (s14-control-sample :k pre))
       (ell (s14-control-sample :ell pre)) (pos (s14-control-sample :pos pre)))
  (and (unsigned-byte-p 8 pc) (< pc 104) (unsigned-byte-p 9 i) (unsigned-byte-p 8 j) (unsigned-byte-p 7 k)
       (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (< ell 5) (implies (member-equal pc '(38 39)) (< i 32)))))
(defun s14-issue-destination-check (pc layer)
 (let* ((row (nth pc *s14-probe-dest-table*)) (site (s14-effect-store-site pc))
        (actual (s14-selected-lanes acl2::*s14-event-destination-indices*
             (s14-logical-destination-mask acl2::*s14-event-destination-indices* (cadr row) layer))))
  (and (equal (s14-issue-fitted-code pc) (car row))
       (natp (s14-logical-destination-mask acl2::*s14-event-destination-indices* (cadr row) layer))
       (equal actual (list (nth (if (equal layer 4) 2 1) site))))))
(defun s14-issue-address-table-checks (pcs)
 (if (endp pcs) t (and (s14-issue-destination-check (car pcs) 0) (s14-issue-destination-check (car pcs) 4)
                       (s14-issue-address-table-checks (cdr pcs)))))
(assert-event (s14-issue-address-table-checks (reverse (s14-native-enable-site-range 104))))
(local (defthmd s14-issue-address-check-of-member
 (implies (and (s14-issue-address-table-checks pcs) (member-equal pc pcs) (or (equal layer 0) (equal layer 4)))
    (s14-issue-destination-check pc layer))
 :hints (("Goal" :induct (len pcs) :in-theory (union-theories '((:induction len) s14-issue-address-table-checks
                    member-equal endp) (theory 'minimal-theory))))))
(local (defthmd s14-issue-bank-enable-only-observes-the-physical-high-layer-cut
 (implies (and (natp ell) (< ell 5))
    (equal (s14-logical-destination-mask indices bank ell)
           (s14-logical-destination-mask indices bank (if (equal ell 4) 4 0))))
 :hints (("Goal" :induct (len indices)
   :in-theory (union-theories '((:induction len) s14-logical-destination-mask natp endp (:e <))
         (theory 'minimal-theory))))))
(local (defthmd s14-issue-indexed-logical-mask-is-natural
 (natp (s14-logical-destination-mask indices bank layer))
 :hints (("Goal" :induct (len indices) :in-theory (enable s14-logical-destination-mask)))))
(local (defthmd s14-issue-cache-index-guard
 (iff (member-equal pc '(38 39)) (or (equal pc 38) (equal pc 39)))
 :hints (("Goal" :in-theory (enable member-equal)))))
(local (defthmd s14-issue-u3-layer-is-natural
 (implies (unsigned-byte-p 3 ell) (natp ell))
 :hints (("Goal" :in-theory (enable unsigned-byte-p natp)))))
(defthmd s14-issue-all-104-physical-destinations-are-the-real-address-pins-of-the-same-port-that-later-writes
 (let* ((ell (s14-control-sample :ell pre)) (site (s14-effect-store-site pc))
        (lane (nth (nth (if (equal ell 4) 2 1) site) acl2::*s14-native-event-lanes*)))
  (implies (and (member-equal pc (reverse (s14-native-enable-site-range 104))) (s14-issue-native-address-domain pc pre))
     (equal (s14-issue-destination-address-from-the-port pc pre) (s14-lane-address lane t pre))))
 :hints (("Goal" :use
  ((:instance s14-issue-address-check-of-member
       (pcs (reverse (s14-native-enable-site-range 104))) (layer (if (equal (s14-control-sample :ell pre) 4) 4 0)))
   (:instance s14-issue-bank-enable-only-observes-the-physical-high-layer-cut
        (indices acl2::*s14-event-destination-indices*) (bank (cadr (nth pc *s14-probe-dest-table*))) (ell (s14-control-sample :ell pre)))
   (:instance s14-physical-issue-destination-decoder-names-the-real-write-lane
        (i (s14-control-sample :i pre)) (j (s14-control-sample :j pre)) (k (s14-control-sample :k pre))
        (ell (s14-control-sample :ell pre)) (pos (s14-control-sample :pos pre))))
   :in-theory (union-theories '(s14-issue-native-address-domain s14-issue-destination-check
        s14-issue-destination-address-from-the-port s14-recover-physical-destination
        (:e s14-issue-address-table-checks) (:e reverse) (:e s14-native-enable-site-range) s14-issue-cache-index-guard
        s14-issue-u3-layer-is-natural s14-issue-indexed-logical-mask-is-natural (:e endp) endp (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
