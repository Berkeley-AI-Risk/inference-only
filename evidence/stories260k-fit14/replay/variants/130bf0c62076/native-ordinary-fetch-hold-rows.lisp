(in-package "SV")

(include-book "native-ordinary-fetch-hold-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-observer-data" :dir :fit14-fetch-data :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-ordinary-fetch-qualified-phase-has-a-known-strobe-mask
   (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
      (natp (s14-sampled-storage-strobes acl2::*s14-native-event-lanes*
                                        (s14-public-native-pre prior 1 rx))))
   :hints (("Goal"
     :use ((:instance s14-event-original-running-service-establishes-the-actual-public-controls (s ref))
           (:instance s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
           (:instance s14-fetch-native-sample-names-the-static-mask-at-the-reached-pc-bank-and-layer
             (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                             (nfix (acl2::tp-get :age ref)) prior rx)))
           (:instance s14-fetch-all-390-addressed-cases-have-no-writes-and-exactly-one-physical-row-per-required-bank
             (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                             (nfix (acl2::tp-get :age ref)) prior rx))
             (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior)))))
     :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-fetch-table-coverage-p
                                  s14-fetch-pinned-site-p s14-fetch-site-layer)
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-a-known-mask-has-a-binary-read-contact
   (implies (and (member-equal lane lanes) (natp (s14-sampled-storage-strobes lanes pre)))
            (bitp (s14-probe-bit (nth 2 lane) pre)))
   :hints (("Goal" :induct (len lanes)
     :in-theory (e/d (s14-sampled-storage-strobes member-equal)
                     (s14-probe-bit bitp logapp nth))))))

(local
 (defthmd s14-ordinary-fetch-known-probe-is-the-raw-contact
   (implies (and (svex-env-p snapshot) (stringp wire)
                 (bitp (s14-probe-bit wire snapshot)))
            (equal (svex-env-lookup wire snapshot) (s14-probe-bit wire snapshot)))
   :hints (("Goal" :cases ((hons-assoc-equal wire snapshot))
     :in-theory (enable s14-probe-bit hons-get svex-env-lookup svar-fix bitp)))))

(local
 (defthmd s14-ordinary-fetch-pre-is-the-low-contact-snapshot
   (equal (s14-public-native-pre prior 1 rx)
          (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
   :hints (("Goal" :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
                    s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
                   (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-read-contact-is-the-native-enable
   (let* ((wire (nth 2 (s14-ordinary-fetch-lane bank)))
          (pre (s14-public-native-pre prior 1 rx)))
     (implies (and (s14-intake-response-bank-p bank) (stringp wire)
                   (bitp (s14-probe-bit wire pre)))
       (equal (s14-intake-read-enable bank prior rx) (s14-probe-bit wire pre))))
   :hints (("Goal"
     :use (s14-fetch-before-and-after-are-native-contact-environments
           (:instance s14-ordinary-fetch-known-probe-is-the-raw-contact
             (wire (nth 2 (s14-ordinary-fetch-lane bank))) (snapshot (s14-public-native-pre prior 1 rx))))
     :in-theory (union-theories '(s14-intake-read-enable s14-ordinary-fetch-lane
          s14-scalar-clock-word s14-scratch-sampled-read-enable
          s14-ordinary-fetch-pre-is-the-low-contact-snapshot
          s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-ordinary-fetch-bank-lane-count (bank lanes)
   (if (endp lanes) 0
     (+ (if (equal bank (caar lanes)) 1 0)
        (s14-ordinary-fetch-bank-lane-count bank (cdr lanes))))))

(local
 (defthmd s14-ordinary-fetch-bank-lane-count-is-natural
   (natp (s14-ordinary-fetch-bank-lane-count bank lanes))
   :hints (("Goal" :induct (len lanes) :in-theory (enable s14-ordinary-fetch-bank-lane-count)))))

(local
 (defthmd s14-ordinary-fetch-banks-have-one-literal-lane
   (implies (s14-intake-response-bank-p bank)
      (and (not (equal bank :unobserved-enable))
           (equal (s14-ordinary-fetch-bank-lane-count bank acl2::*s14-native-event-lanes*) 1)
           (equal (assoc-equal bank acl2::*s14-native-event-lanes*) (s14-ordinary-fetch-lane bank))
           (member-equal (s14-ordinary-fetch-lane bank) acl2::*s14-native-event-lanes*)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-intake-response-bank-p s14-ordinary-fetch-bank-lane-count
         s14-ordinary-fetch-lane assoc-equal member-equal (:e s14-scalar-native-lane)
         (:e s14-native-scratch-row) (:e consp) (:e car) (:e cdr) (:e endp) (:e equal) (:e binary-+)
         car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-bank-without-a-lane-has-no-physical-row
   (implies (and (not (equal bank :unobserved-enable))
                (equal (s14-ordinary-fetch-bank-lane-count bank lanes) 0))
     (not (assoc-equal bank (s14-active-physical-rows lanes index nil pre post))))
   :hints (("Goal" :induct (s14-row-mask-induction lanes index)
     :in-theory (e/d (s14-row-mask-induction s14-active-physical-rows
                      s14-ordinary-fetch-bank-lane-count s14-ordinary-fetch-bank-lane-count-is-natural)
                     (s14-probe-bit s14-lane-address s14-lane-word nth))))))

(local
 (defthmd s14-ordinary-fetch-unique-lane-determines-the-physical-row
   (let ((lane (assoc-equal bank lanes)))
     (implies (and (natp index-start)
                   (not (equal bank :unobserved-enable))
                   (natp (s14-sampled-storage-strobes lanes pre))
                   (equal (s14-ordinary-fetch-bank-lane-count bank lanes) 1))
       (equal (assoc-equal bank (s14-active-physical-rows lanes index-start nil pre post))
              (and (equal (s14-probe-bit (nth 2 lane) pre) 1)
                   (list bank (+ index-start (s14-scratch-lane-position bank lanes))
                         (s14-lane-address lane nil pre) (s14-lane-word lane nil post))))))
   :hints (("Goal" :induct (s14-row-mask-induction lanes index-start)
     :in-theory (e/d (s14-row-mask-induction s14-active-physical-rows s14-sampled-storage-strobes
              s14-ordinary-fetch-bank-lane-count s14-scratch-lane-position
              s14-ordinary-fetch-bank-lane-count-is-natural
              s14-ordinary-fetch-bank-without-a-lane-has-no-physical-row)
             (s14-probe-bit s14-lane-address s14-lane-word logapp nth bitp))))))

(local
 (defthm s14-ordinary-fetch-lane-position-is-natural
   (natp (s14-scratch-lane-position bank lanes))
   :rule-classes :type-prescription
   :hints (("Goal" :induct (s14-scratch-lane-position bank lanes)
            :in-theory (enable s14-scratch-lane-position)))))

(defthmd s14-ordinary-fetch-ordered-row-is-the-actual-enabled-native-lane
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx))
       (lane (s14-ordinary-fetch-lane bank))
       (enable (s14-intake-read-enable bank prior rx)))
    (implies (and (s14-intake-response-bank-p bank)
                  (s14-fetch-qualified-observer-phase-p prior rx ref))
      (and (bitp enable)
           (equal (assoc-equal bank (s14-intake-ordered-rows pc prior rx))
                  (and (equal enable 1)
                       (list bank (s14-scratch-lane-position bank acl2::*s14-native-event-lanes*)
                             (s14-lane-address lane nil pre) (s14-lane-word lane nil post)))))))
  :hints (("Goal"
    :use (s14-ordinary-fetch-qualified-phase-has-a-known-strobe-mask
          s14-ordinary-fetch-banks-have-one-literal-lane
          s14-ordinary-fetch-catalog-matches-the-physical-response-banks
          s14-ordinary-fetch-read-contact-is-the-native-enable
          s14-fetch-intake-rows-are-the-literal-observer-rows
          s14-fetch-observer-qualified-phases-sample-the-checked-rows
          (:instance s14-ordinary-fetch-a-known-mask-has-a-binary-read-contact
            (lane (s14-ordinary-fetch-lane bank)) (lanes acl2::*s14-native-event-lanes*)
            (pre (s14-public-native-pre prior 1 rx)))
          (:instance s14-ordinary-fetch-unique-lane-determines-the-physical-row
            (lanes acl2::*s14-native-event-lanes*) (index-start 0)
            (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))))
    :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-effect-real-fetch-rows
                 s14-fetch-history-order-preserves-row-lookup acl2::unicity-of-0 acl2::fix
                 (:type-prescription s14-ordinary-fetch-lane-position-is-natural)
                 (:e natp) (:e bitp) (:e nfix) (:e binary-+))
                                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defun s14-ordinary-fetch-age-one-schedule-p (n)
   (if (zp n) t
     (and (not (intersectp-eq *s14-effect-banks* (s14-operand-fetch-banks-at-age (1- n) 1)))
          (s14-ordinary-fetch-age-one-schedule-p (1- n))))))

(local (assert-event (s14-ordinary-fetch-age-one-schedule-p 104)))

(local
 (defthmd s14-ordinary-fetch-no-shared-bank-if-schedule-is-disjoint
   (implies (and (member-equal bank left) (not (intersectp-equal left right)))
            (not (member-equal bank right)))
   :hints (("Goal" :induct (len left)))))

(local
 (defthmd s14-ordinary-fetch-checked-age-one-schedule-excludes-each-bank
   (implies (and (s14-ordinary-fetch-age-one-schedule-p n) (natp n) (natp pc) (< pc n)
                 (member-equal bank *s14-effect-banks*))
      (not (member-equal bank (s14-operand-fetch-banks-at-age pc 1))))
   :hints (("Goal" :induct (s14-ordinary-fetch-age-one-schedule-p n)
     :in-theory (e/d (s14-ordinary-fetch-age-one-schedule-p
                      s14-ordinary-fetch-no-shared-bank-if-schedule-is-disjoint)
                     (s14-operand-fetch-banks-at-age intersectp-equal member-equal))))))

(local
 (defthmd s14-ordinary-fetch-a-row-has-a-scheduled-key
   (implies (and (assoc-equal bank rows) (subsetp-equal (strip-cars rows) scheduled) (alistp rows))
            (member-equal bank scheduled))
   :hints (("Goal" :induct (len rows)))))

(defthmd s14-ordinary-fetch-all-age-one-rows-hold-the-ordinary-registers
  (let ((pc (nth 2 (m5d-vg-cursor-view prior))))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (equal (nfix (acl2::tp-get :age ref)) 1)
                  (s14-intake-response-bank-p bank))
      (and (not (assoc-equal bank (s14-intake-ordered-rows pc prior rx)))
           (equal (s14-intake-read-enable bank prior rx) 0))))
  :hints (("Goal"
    :use (s14-ordinary-fetch-ordered-row-is-the-actual-enabled-native-lane
          s14-ordinary-fetch-catalog-matches-the-physical-response-banks
          s14-fetch-intake-rows-are-the-literal-observer-rows
          s14-fetch-history-table-rows-have-the-scheduled-banks
          (:instance s14-ordinary-fetch-checked-age-one-schedule-excludes-each-bank
             (pc (nth 2 (m5d-vg-cursor-view prior))) (n 104))
          (:instance s14-ordinary-fetch-a-row-has-a-scheduled-key
             (rows (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view prior)) 1 prior rx))
             (scheduled (s14-operand-fetch-banks-at-age (nth 2 (m5d-vg-cursor-view prior)) 1))))
    :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-intake-ordinarily-signed-role-p
                 s14-fetch-history-order-preserves-row-lookup (:e s14-ordinary-fetch-age-one-schedule-p) (:e natp)
                 bitp (:e equal) car-cons cdr-cons)
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
