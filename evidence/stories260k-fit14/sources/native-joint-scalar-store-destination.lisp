; Connect a checked scheduled scalar write to the literal original destination.
(in-package "SV")

(include-book "native-joint-scalar-store-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-scalar-store-transaction-selects-the-decoded-address
   (equal (nth 2 (acl2::tp-transaction decoded ram rom tape))
          (acl2::tp-address (cadar decoded) (cadr decoded)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-transaction nth (:e zp) (:e binary-+)
           (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-physical-scratch-coordinate-pc-is-current-view-pc
   (equal (nth 0 (s14-scratch-board-coordinate prior rx))
          (nth 2 (m5d-vg-cursor-view prior)))
   :hints (("Goal"
     :use (s14-physical-scratch-address-counters-are-the-current-cursor-coordinates)
     :in-theory (union-theories '(nth (:e zp) (:e equal) car-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-running-original-store-destination-is-the-address-of-its-fitted-template
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (template (cadr (nth pc *s14-pc-insns*))))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (equal (nth 2 (s14-scratch-original-txn rom ref))
             (acl2::tp-address template (cadr (acl2::s14-cold-current-decode ref))))))
  :hints (("Goal"
    :use (s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
          (:instance s14-physical-scratch-coordinate-pc-is-current-view-pc
            (rx (cadr pins)))
          (:instance s14-scalar-store-transaction-selects-the-decoded-address
            (decoded (acl2::s14-cold-current-decode ref))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
          m5ds-cache-engine-invariant acl2::m5d-engine-valid acl2::m5d-inflight
          s14-scratch-original-txn acl2::s14-cold-current-decode acl2::nfix-when-natp
          s14-scratch-reached-cursor-agrees s14-scratch-board-instruction
          car-cons cdr-cons (:e zp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defun s14-fitted-scalar-destination-templates-have-no-indices (pcs)
   (if (endp pcs) t
     (let ((dst (cadr (nth (car pcs) *s14-pc-insns*))))
       (and (implies (assoc-eq (car dst) *s14-physical-scalar-registers*) (equal (cdr dst) nil))
            (s14-fitted-scalar-destination-templates-have-no-indices (cdr pcs)))))))

(local (assert-event (s14-fitted-scalar-destination-templates-have-no-indices
                     (reverse (s14-native-enable-site-range 104)))))

(local
 (defthmd s14-listed-scalar-destination-template-has-no-index
   (implies (and (member-equal pc pcs) (assoc-eq bank *s14-physical-scalar-registers*)
                 (equal bank (car (cadr (nth pc *s14-pc-insns*))))
                 (s14-fitted-scalar-destination-templates-have-no-indices pcs))
     (equal (cdr (cadr (nth pc *s14-pc-insns*))) nil))
   :hints (("Goal"
     :induct (s14-fitted-scalar-destination-templates-have-no-indices pcs)
     :in-theory (union-theories '(s14-fitted-scalar-destination-templates-have-no-indices
          (:induction s14-fitted-scalar-destination-templates-have-no-indices)
          member-equal endp (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-tp-address-of-scalar-is-its-singleton-if-the-destination-selects-it
   (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                 (implies (equal (car dst) bank) (equal (cdr dst) nil)))
     (equal (equal (acl2::tp-address dst env) (list bank))
            (and dst (equal (car dst) bank))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-address acl2::tp-indices assoc-equal
           (:e car) (:e cdr) (:e consp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-nonterminal-scalar-write-selects-the-retained-original-destination
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (dst (nth 2 (s14-scratch-original-txn rom ref))))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-scratch-original-write-clock rom ref)
                  (not (s14-event-cursor-can-complete view)))
      (equal (cadr (s14-scalar-clock-word bank prior 1 rx))
             (if (equal dst (list bank)) 1 0))))
  :hints (("Goal"
    :use (s14-aligned-nonterminal-scalar-write-strobe-selects-the-original-template-bank
          s14-running-original-store-destination-is-the-address-of-its-fitted-template
          s14-aligned-running-write-clock-has-the-original-instruction-mask
          (:instance s14-listed-scalar-destination-template-has-no-index
            (pc (nth 2 (m5d-vg-cursor-view prior)))
            (pcs (reverse (s14-native-enable-site-range 104))))
          (:instance s14-tp-address-of-scalar-is-its-singleton-if-the-destination-selects-it
            (dst (cadr (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-pc-insns*)))
            (env (cadr (acl2::s14-cold-current-decode ref)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          (:e reverse) (:e s14-native-enable-site-range)
          (:e s14-fitted-scalar-destination-templates-have-no-indices)
          (:e assoc-equal) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
