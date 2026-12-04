(in-package "SV")
(include-book "native-effect-fetch-sites" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-fetch-families" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-fetch-table-mask (site layer)
 (let ((pc (nth 0 site)) (age (nth 1 site)) (idx (nth 2 site)))
  (s14-effect-fetch-amount pc age layer (s14-effect-fetch-bank-family pc age) idx)))
(defun s14-fetch-table-ports (site layer)
 (s14-effect-selected-port-locations acl2::*s14-native-event-lanes* 0 (s14-fetch-table-mask site layer) nil))
(defun s14-fetch-table-roles (site) (cadr (nth (nth 0 site) *s14-native-observer-roles*)))
(defun s14-fetch-table-coverage-p (site layer)
 (let* ((pc (nth 0 site)) (age (nth 1 site)) (ports (s14-fetch-table-ports site layer))
        (names (s14-fetch-port-families ports)))
  (and (natp pc) (< pc 104) (or (eql age 0) (eql age 1)) (natp (s14-fetch-table-mask site layer))
       (not (s14-effect-selected-port-locations acl2::*s14-native-event-lanes* 0 (s14-fetch-table-mask site layer) t))
       (no-duplicatesp-equal names) (s14-fetch-reversible-address-families ports)
       (not (s14-fetch-remaining-bank-names (s14-fetch-table-roles site) names))
       (subsetp-equal (s14-operand-fetch-banks-at-age pc age) names)
       (subsetp-equal names (s14-operand-fetch-banks-at-age pc age)))))
(defun s14-fetch-table-all-covered (sites)
 (if (endp sites) t (and (s14-fetch-table-coverage-p (car sites) 0) (s14-fetch-table-coverage-p (car sites) 4)
                          (s14-fetch-table-all-covered (cdr sites)))))
(assert-event (and (equal (len *s14-effect-fetch-sites*) 390) (s14-fetch-table-all-covered *s14-effect-fetch-sites*)))
(local (defthmd s14-fetch-coverage-member
 (implies (and (s14-fetch-table-all-covered sites) (member-equal site sites) (or (equal layer 4) (equal layer 0)))
          (s14-fetch-table-coverage-p site layer))
 :hints (("Goal" :induct (len sites) :in-theory (union-theories '((:induction len) s14-fetch-table-all-covered member-equal endp)
             (theory 'minimal-theory))))))
(defthmd s14-fetch-all-390-addressed-cases-have-no-writes-and-exactly-one-physical-row-per-required-bank
 (implies (and (member-equal site *s14-effect-fetch-sites*) (or (equal layer 4) (equal layer 0)))
          (s14-fetch-table-coverage-p site layer))
 :hints (("Goal" :use ((:instance s14-fetch-coverage-member (sites *s14-effect-fetch-sites*)))
          :in-theory (union-theories '((:e s14-fetch-table-all-covered)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd s14-fetch-read-location-list-sample
 (equal (s14-captured-reads-at-mask lanes idx mask pre post)
        (s14-effect-sample-port-locations (s14-effect-selected-port-locations lanes idx mask nil) nil pre post))
 :hints (("Goal" :induct (s14-captured-reads-at-mask lanes idx mask pre post)
     :in-theory (union-theories '(s14-captured-reads-at-mask s14-effect-selected-port-locations
        s14-effect-sample-port-locations endp car-cons cdr-cons (:e s14-effect-sample-port-locations))
       (theory 'minimal-theory))))))
(local (defthmd s14-fetch-write-location-list-sample
 (equal (s14-effect-written-rows-at-mask lanes idx mask pre)
        (s14-effect-sample-port-locations (s14-effect-selected-port-locations lanes idx mask t) t pre post))
 :hints (("Goal" :induct (s14-effect-written-rows-at-mask lanes idx mask pre)
     :in-theory (union-theories '(s14-effect-written-rows-at-mask s14-effect-selected-port-locations
        s14-effect-sample-port-locations endp car-cons cdr-cons (:e s14-effect-sample-port-locations))
       (theory 'minimal-theory))))))
(local (defthmd s14-fetch-port-list-remains-an-alist
 (implies (alistp rows) (alistp (remove1-equal e rows)))
 :hints (("Goal" :induct (len rows) :in-theory (enable alistp remove1-equal)))))
(local (defthmd s14-fetch-unclaimed-is-an-alist
 (implies (alistp rows) (alistp (s14-unclaimed-read-rows roles rows)))
 :hints (("Goal" :induct (s14-unclaimed-read-rows roles rows)
   :in-theory (union-theories '(s14-unclaimed-read-rows s14-fetch-port-list-remains-an-alist)
        (theory 'minimal-theory))))))
(local (defthmd s14-fetch-take-cars-preserves-an-alists-emptiness
 (implies (alistp rows) (iff (strip-cars rows) rows))
 :hints (("Goal" :expand ((strip-cars rows) (alistp rows)) :in-theory (enable endp)))))
(local (defthmd s14-fetch-no-banks-left-means-no-observed-row-left
 (implies (and (alistp rows) (not (s14-fetch-remaining-bank-names roles (strip-cars rows))))
          (not (s14-unclaimed-read-rows roles rows)))
 :hints (("Goal" :use (s14-fetch-unclaimed-real-rows-can-be-checked-by-their-bank-names-alone
          s14-fetch-unclaimed-is-an-alist (:instance s14-fetch-take-cars-preserves-an-alists-emptiness
                     (rows (s14-unclaimed-read-rows roles rows))))
    :in-theory (theory 'minimal-theory) :do-not-induct t))))
(local (defthmd s14-fetch-sampling-no-port-produces-no-record
 (equal (s14-effect-sample-port-locations nil wr pre post) nil)
 :hints (("Goal" :in-theory (enable s14-effect-sample-port-locations)))))
(defthmd s14-fetch-all-real-source-rows-are-covered-and-share-exactly-the-required-banks
 (let ((real (s14-effect-real-fetch-rows pre post)))
  (implies (and (member-equal site *s14-effect-fetch-sites*) (or (equal layer 4) (equal layer 0))
       (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre) (s14-fetch-table-mask site layer)))
   (and (not (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post))
        (equal real (s14-effect-sample-port-locations (s14-fetch-table-ports site layer) nil pre post))
        (no-duplicatesp-equal (strip-cars real)) (no-duplicatesp-equal (s14-lane-events :read owner real))
        (not (s14-unclaimed-read-rows (s14-fetch-table-roles site) real)))))
 :hints (("Goal" :use
    (s14-fetch-all-390-addressed-cases-have-no-writes-and-exactly-one-physical-row-per-required-bank
     (:instance s14-captured-read-rows-are-exactly-the-sampled-port-read-events (lanes acl2::*s14-native-event-lanes*) (idx 0))
     (:instance s14-effect-actual-write-rows-come-from-all-physical-storage-strobes (lanes acl2::*s14-native-event-lanes*) (idx 0))
     (:instance s14-fetch-read-location-list-sample (lanes acl2::*s14-native-event-lanes*) (idx 0) (mask (s14-fetch-table-mask site layer)))
     (:instance s14-fetch-write-location-list-sample (lanes acl2::*s14-native-event-lanes*) (idx 0) (mask (s14-fetch-table-mask site layer)))
     (:instance s14-fetch-measured-read-addresses-name-the-selected-physical-banks (locations (s14-fetch-table-ports site layer)))
     (:instance s14-fetch-distinct-selected-banks-cannot-emit-an-identical-native-read
        (rows (s14-effect-sample-port-locations (s14-fetch-table-ports site layer) nil pre post)))
     (:instance s14-fetch-no-banks-left-means-no-observed-row-left (roles (s14-fetch-table-roles site))
        (rows (s14-effect-sample-port-locations (s14-fetch-table-ports site layer) nil pre post))))
   :in-theory (union-theories '(s14-fetch-table-coverage-p s14-effect-real-fetch-rows s14-fetch-table-ports
        s14-fetch-sampling-no-port-produces-no-record (:e s14-effect-sample-port-locations) endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
