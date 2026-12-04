; Decode the selected V2 STORE destination from the actual fitted row.
(in-package "SV")

(include-book "native-joint-scratch-observer-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scheduled-port-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-actual-key" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defund s14-ordinary-store-site-matches-its-bank-row-p (pc)
   (let* ((dst (cadr (nth pc *s14-pc-insns*)))
          (bank (car dst))
          (site (s14-effect-store-site pc))
          (row (s14-native-scratch-row bank)))
     (and (implies (or (assoc-eq bank acl2::*s14-scratch-layout*)
                       (assoc-eq bank *s14-physical-scalar-registers*))
            (and (equal (nth (nth 1 site) acl2::*s14-native-event-lanes*) row)
                 (equal (nth (nth 2 site) acl2::*s14-native-event-lanes*) row)))
          (implies (assoc-eq bank *s14-physical-scalar-registers*)
            (and (true-listp dst) (equal (cdr dst) nil)))))))

(local
 (defun s14-ordinary-store-sites-match-their-bank-rows-p (pcs)
   (if (endp pcs) t
     (and (s14-ordinary-store-site-matches-its-bank-row-p (car pcs))
          (s14-ordinary-store-sites-match-their-bank-rows-p (cdr pcs))))))

(local (assert-event (s14-ordinary-store-sites-match-their-bank-rows-p
                       (reverse (s14-native-enable-site-range 104)))))

(local
 (defthmd s14-listed-ordinary-store-site-matches-its-bank-row
   (implies (and (member-equal pc pcs)
                 (s14-ordinary-store-sites-match-their-bank-rows-p pcs))
     (s14-ordinary-store-site-matches-its-bank-row-p pc))
   :hints (("Goal"
     :induct (s14-ordinary-store-sites-match-their-bank-rows-p pcs)
     :in-theory (union-theories '(s14-ordinary-store-sites-match-their-bank-rows-p
           (:induction s14-ordinary-store-sites-match-their-bank-rows-p)
           member-equal endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-fitted-store-observer-and-instruction-use-the-same-site
   (let* ((view (m5d-vg-cursor-view prior))
          (pc (nth 2 view))
          (dst (cadr (s14-scratch-board-instruction prior rx)))
          (bank (car dst))
          (lane (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)))
     (implies (member-equal pc (reverse (s14-native-enable-site-range 104)))
       (and (implies (or (assoc-eq bank acl2::*s14-scratch-layout*)
                         (assoc-eq bank *s14-physical-scalar-registers*))
              (equal lane (s14-native-scratch-row bank)))
            (implies (assoc-eq bank *s14-physical-scalar-registers*)
              (equal dst (list bank))))))
   :hints (("Goal"
     :use ((:instance s14-listed-ordinary-store-site-matches-its-bank-row
              (pc (nth 2 (m5d-vg-cursor-view prior)))
              (pcs (reverse (s14-native-enable-site-range 104))))
           s14-physical-scratch-address-counters-are-the-current-cursor-coordinates)
     :in-theory (union-theories '(s14-ordinary-store-site-matches-its-bank-row-p
           s14-scratch-board-instruction s14-store-original-port
           (:e s14-ordinary-store-sites-match-their-bank-rows-p)
           (:e s14-native-enable-site-range) (:e reverse)
           nth (:e zp) (:e equal) (:e assoc-equal) (:e consp) (:e car) (:e cdr)
           true-listp car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-scalar-store-lane-address-is-its-only-possible-key
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
     (and (equal (s14-lane-address (s14-native-scratch-row bank) t pre) (list bank))
          (equal (s14-scratch-instruction-address (list bank) prior rx) (list bank))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-lane-address s14-native-scratch-row
           s14-scratch-instruction-address acl2::tp-address acl2::tp-indices
           s14-probe-address assoc-equal member-equal nth (:e nth)
           s14-probe-word endp (:e equal) (:e consp) (:e nfix)
           (:e natp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-selected-ordinary-store-lane-address-is-the-retained-original-key
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (arg (cadr (s14-scratch-board-instruction prior rx)))
         (bank (car arg))
         (pre (s14-public-native-pre prior 1 rx))
         (lane (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (member-equal pc (reverse (s14-native-enable-site-range 104)))
                  (or (assoc-eq bank acl2::*s14-scratch-layout*)
                      (assoc-eq bank *s14-physical-scalar-registers*)))
      (equal (s14-lane-address lane t pre)
             (nth 2 (s14-scratch-original-txn rom ref)))))
  :hints (("Goal"
    :use ((:instance s14-fitted-store-observer-and-instruction-use-the-same-site
             (rx (cadr pins)))
          (:instance s14-running-ordinary-scratch-observer-address-is-the-original-m1-key
             (writep t) (arg (cadr (s14-scratch-board-instruction prior (cadr pins)))))
          (:instance s14-scalar-store-lane-address-is-its-only-possible-key
             (bank (car (cadr (s14-scratch-board-instruction prior (cadr pins)))))
             (rx (cadr pins)) (pre (s14-public-native-pre prior 1 (cadr pins))))
          s14-aligned-running-scratch-destination-is-the-original-transaction-destination)
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
