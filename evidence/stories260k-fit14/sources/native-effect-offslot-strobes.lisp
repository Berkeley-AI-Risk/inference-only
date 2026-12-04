(in-package "SV")
(include-book "native-effect-store-sites" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-phase-eval" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
; The slow divider/root occupy age 7 without writing anything.
; Also check the opposite age 127 on every ordinary single-slot opcode.
(defun s14-offslot-age (pc) (if (eql (car (s14-effect-store-site pc)) 127) 7 127))
(defund s14-offslot-select (pc term)
 (let ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
  (s14-effect-when-equal (nth 0 old) 1
   (s14-effect-when-equal (nth 2 old) (nfix pc) (s14-effect-when-equal (nth 3 old) (s14-offslot-age pc) term 0) 0) 0)))
(defund s14-offslot-strobes (pc)
 (s14-offslot-select pc (s14-snapshot-fitted-strobe-expression)))
(defun s14-offslot-certificates (pcs)
 (declare (xargs :mode :program))
 (if (endp pcs) nil
  (let* ((pc (car pcs)) (proof (s14-public-proof-for-difference
       (s14-public-bit-difference (s14-offslot-strobes pc) 0) *s14-native-cursor-non-exp-mask*)))
    (acons pc proof (s14-offslot-certificates (cdr pcs))))))
(make-event (value `(defconst *s14-offslot-certificates* ',(s14-offslot-certificates (reverse (s14-native-enable-site-range 104))))))
(defun s14-offslot-all-checked (entries)
 (if (endp entries) t
  (and (s14-snapshot-verified-proof (s14-public-bit-difference (s14-offslot-strobes (caar entries)) 0)
          *s14-native-cursor-non-exp-mask* (cdar entries)) (s14-offslot-all-checked (cdr entries)))))
(assert-event (and (s14-offslot-all-checked *s14-offslot-certificates*)
                   (equal (strip-cars *s14-offslot-certificates*) (reverse (s14-native-enable-site-range 104)))))
(local (defthmd s14-offslot-select-proof
 (implies (and (s14-offslot-all-checked entries) (member-equal pc (strip-cars entries)))
     (s14-snapshot-verified-proof (s14-public-bit-difference (s14-offslot-strobes pc) 0)
            *s14-native-cursor-non-exp-mask* (cdr (assoc-equal pc entries))))
 :hints (("Goal" :induct (len entries) :in-theory (union-theories '((:induction len) s14-offslot-all-checked
             member-equal strip-cars assoc-equal endp car-cons cdr-cons) (theory 'minimal-theory))))))
(local (defthmd s14-offslot-native-value
 (implies (and (member-equal pc (reverse (s14-native-enable-site-range 104))) (svex-env-boolmasks-ok env *s14-native-cursor-non-exp-mask*))
     (equal (svex-eval (s14-offslot-strobes pc) env) 0))
 :hints (("Goal" :use ((:instance s14-offslot-select-proof (entries *s14-offslot-certificates*))
       (:instance s14-public-verified-outputs-agree (lhs (s14-offslot-strobes pc)) (rhs 0)
          (proof (cdr (assoc-equal pc *s14-offslot-certificates*))) (masks *s14-native-cursor-non-exp-mask*)))
    :in-theory (union-theories '((:e s14-offslot-all-checked) (:e strip-cars) (:e svar-boolmasks-p) (:e reverse)
      (:e s14-native-enable-site-range) s14-event-routed-eval-int (:e integerp)) (theory 'minimal-theory)) :do-not-induct t))))
(defund s14-offslot-cursor-p (pc view)
 (and (equal (nth 0 view) 1) (equal (nth 2 view) (nfix pc)) (equal (nth 3 view) (s14-offslot-age pc))))
(local (defthmd s14-offslot-select-true-in-right-state
 (implies (s14-offslot-cursor-p pc (m5d-vg-cursor-view env))
       (equal (svex-eval (s14-offslot-select pc term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(s14-offslot-cursor-p s14-offslot-select
          s14-effect-fit-selects-on-real-four-valued-equality s14-event-routed-old-field-of-environment
          s14-event-routed-eval-int (:type-prescription nfix) (:type-prescription s14-offslot-age) (:e integerp) (:e <) (:e natp))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-offslot-real-104-site-sample-is-zero-on-the-age-reserved-for-the-other-engine-length
 (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
          (member-equal pc (reverse (s14-native-enable-site-range 104))) (s14-offslot-cursor-p pc (m5d-vg-cursor-view prior)))
    (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* (s14-public-native-pre prior 1 rx)) 0))
 :hints (("Goal" :use ((:instance s14-offslot-native-value (env (s14-public-native-base 1 rx prior)))
       (:instance s14-non-exp-cursor-mask-follows-from-fitted-prior-state (rst 1))
       (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
       (:instance s14-the-original-94-strobe-observer-is-a-function-of-only-low-clock-board-state (rst 1)))
    :in-theory (union-theories '(s14-offslot-strobes s14-offslot-select-true-in-right-state s14-native-non-exp-cursor-mask-known
         s14-event-routed-one-base s14-event-routed-one-pre (:e s14-native-strobe-catalog) (:e s14-snapshot-classify-strobes) (:e bitp))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
