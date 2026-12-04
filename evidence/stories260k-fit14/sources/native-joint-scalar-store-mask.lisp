; Check the scalar write enables for the full original fitted schedule.
(in-package "SV")

(include-book "native-joint-scalar-strobes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scheduled-port-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defund s14-scheduled-scalar-store-mask (pc upperp)
   (s14-effect-store-one-hot (nth (if upperp 2 1) (s14-effect-store-site pc)))))

(local
 (defun s14-scalar-store-template-catalog-p (pcs)
   (if (endp pcs) t
     (let* ((pc (car pcs))
            (destination (cadr (nth pc *s14-pc-insns*))))
       (and (s14-scheduled-scratch-mask-obeys-template-p *s14-physical-scalar-registers*
              (s14-scheduled-scalar-store-mask pc nil) nil destination)
            (s14-scheduled-scratch-mask-obeys-template-p *s14-physical-scalar-registers*
              (s14-scheduled-scalar-store-mask pc t) nil destination)
            (s14-scalar-store-template-catalog-p (cdr pcs)))))))

(local (assert-event (s14-scalar-store-template-catalog-p
                     (reverse (s14-native-enable-site-range 104)))))

(local
 (defthmd s14-scalar-store-catalog-supplies-each-instruction-mask
   (implies (and (member-equal pc pcs) (booleanp upperp)
                 (s14-scalar-store-template-catalog-p pcs))
     (s14-scheduled-scratch-mask-obeys-template-p *s14-physical-scalar-registers*
       (s14-scheduled-scalar-store-mask pc upperp) nil (cadr (nth pc *s14-pc-insns*))))
   :hints (("Goal"
     :induct (s14-scalar-store-template-catalog-p pcs)
     :in-theory (e/d (s14-scalar-store-template-catalog-p member-equal booleanp)
                    (s14-scheduled-scalar-store-mask
                     s14-scheduled-scratch-mask-obeys-template-p))))))

(local
 (defthmd s14-checked-scalar-store-bit-selects-the-template-destination
   (implies (and (assoc-eq bank layout)
                 (s14-scheduled-scratch-mask-obeys-template-p layout mask nil destination))
     (iff (logbitp (s14-scheduled-scratch-strobe-bit bank t) mask)
          (and destination (equal (car destination) bank))))
   :hints (("Goal"
     :induct (s14-scheduled-scratch-mask-obeys-template-p layout mask nil destination)
     :in-theory (e/d (s14-scheduled-scratch-mask-obeys-template-p assoc-equal)
                    (s14-scheduled-scratch-strobe-bit logbitp))))))

(defthmd s14-the-original-store-catalog-selects-each-fitted-scalar-write-bit
  (let* ((destination (cadr (nth pc *s14-pc-insns*)))
         (mask (s14-effect-store-one-hot (nth (if upperp 2 1) (s14-effect-store-site pc)))))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (booleanp upperp)
                  (member-equal pc (reverse (s14-native-enable-site-range 104))))
      (iff (logbitp (s14-scheduled-scratch-strobe-bit bank t) mask)
           (and destination (equal (car destination) bank)))))
  :hints (("Goal"
    :use ((:instance s14-scalar-store-catalog-supplies-each-instruction-mask
             (pcs (reverse (s14-native-enable-site-range 104))))
          (:instance s14-checked-scalar-store-bit-selects-the-template-destination
             (layout *s14-physical-scalar-registers*)
             (mask (s14-scheduled-scalar-store-mask pc upperp))
             (destination (cadr (nth pc *s14-pc-insns*)))))
    :in-theory (union-theories '(s14-scheduled-scalar-store-mask
          (:e s14-scalar-store-template-catalog-p) (:e s14-native-enable-site-range)
          (:e reverse) (:e booleanp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-a-fitted-one-hot-store-mask-is-a-natural
   (natp (s14-effect-store-one-hot i))
   :hints (("Goal" :in-theory (enable s14-effect-store-one-hot ash)))))

(local
 (defthmd s14-logbit-is-the-numeric-checked-mask-bit
   (equal (logbit n mask) (if (logbitp n mask) 1 0))
   :hints (("Goal" :in-theory (enable logbit)))))

(defthmd s14-aligned-nonterminal-scalar-write-strobe-selects-the-original-template-bank
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (destination (cadr (nth pc *s14-pc-insns*))))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (bitp rx)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-scratch-original-write-clock rom ref)
                  (not (s14-event-cursor-can-complete view)))
      (equal (cadr (s14-scalar-clock-word bank prior 1 rx))
             (if (and destination (equal (car destination) bank)) 1 0))))
  :hints (("Goal"
    :use (s14-aligned-running-write-clock-has-the-original-instruction-mask
          (:instance s14-the-original-store-catalog-selects-each-fitted-scalar-write-bit
             (pc (nth 2 (m5d-vg-cursor-view prior)))
             (upperp (equal (nth 7 (m5d-vg-cursor-view prior)) 4)))
          (:instance s14-a-binary-observed-storage-mask-supplies-the-actual-scalar-port-strobes
             (rst 1) (rx (cadr pins)))
          (:instance s14-a-fitted-one-hot-store-mask-is-a-natural
             (i (nth (if (equal (nth 7 (m5d-vg-cursor-view prior)) 4) 2 1)
                     (s14-effect-store-site (nth 2 (m5d-vg-cursor-view prior)))))))
    :in-theory (union-theories '(s14-logbit-is-the-numeric-checked-mask-bit
          (:e bitp) (:e equal) (:e booleanp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
