; Every scratch bit in the checked fetch and writeback masks names a
; corresponding original instruction operand or destination.
(in-package "SV")

(include-book "native-scratch-strobe-projection" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-fetch-board" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-store-board" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-scheduled-scratch-argument (bank args)
  (if (endp args) nil
    (if (and (consp (car args)) (equal (caar args) bank)) (car args)
      (s14-scheduled-scratch-argument bank (cdr args)))))

(defund s14-scheduled-scratch-strobe-bit (bank writep)
  (+ (if writep 1 0) (* 2 (s14-scratch-lane-position bank acl2::*s14-native-event-lanes*))))

(defun s14-scheduled-scratch-mask-obeys-template-p (layout mask sources dst)
  (if (endp layout) t
    (let* ((bank (caar layout))
           (src (s14-scheduled-scratch-argument bank sources)))
      (and (implies (logbitp (s14-scheduled-scratch-strobe-bit bank nil) mask)
                    (and (equal (car src) bank) (member-equal src sources)))
           (iff (logbitp (s14-scheduled-scratch-strobe-bit bank t) mask)
                (and dst (equal (car dst) bank)))
           (s14-scheduled-scratch-mask-obeys-template-p (cdr layout) mask sources dst)))))

(local
 (defthmd s14-checked-scratch-mask-facts-at-one-bank
   (let ((src (s14-scheduled-scratch-argument bank sources)))
     (implies (and (s14-scheduled-scratch-mask-obeys-template-p layout mask sources dst)
                   (assoc-eq bank layout))
       (and (implies (logbitp (s14-scheduled-scratch-strobe-bit bank nil) mask)
                     (and (equal (car src) bank) (member-equal src sources)))
            (iff (logbitp (s14-scheduled-scratch-strobe-bit bank t) mask)
                 (and dst (equal (car dst) bank))))))
   :hints (("Goal"
     :induct (s14-scheduled-scratch-mask-obeys-template-p layout mask sources dst)
     :in-theory (e/d (s14-scheduled-scratch-mask-obeys-template-p assoc-equal)
                    (s14-scheduled-scratch-argument s14-scheduled-scratch-strobe-bit logbitp))))))

(local
 (defund s14-fetch-mask-agrees-with-every-scratch-operand (site layer)
   (s14-scheduled-scratch-mask-obeys-template-p acl2::*s14-scratch-layout*
     (s14-fetch-table-mask site layer) (cddr (nth (car site) *s14-pc-insns*)) nil)))

(local
 (defun s14-fetch-scratch-sites-match-their-arguments (sites)
   (if (endp sites) t
     (and (s14-fetch-mask-agrees-with-every-scratch-operand (car sites) 0)
          (s14-fetch-mask-agrees-with-every-scratch-operand (car sites) 4)
          (s14-fetch-scratch-sites-match-their-arguments (cdr sites))))))

(local (assert-event (s14-fetch-scratch-sites-match-their-arguments *s14-effect-fetch-sites*)))

(local
 (defthmd s14-all-listed-fetch-sites-obey-their-scratch-template
   (implies (and (member-equal site sites)
                 (s14-fetch-scratch-sites-match-their-arguments sites)
                 (or (equal layer 0) (equal layer 4)))
     (s14-fetch-mask-agrees-with-every-scratch-operand site layer))
   :hints (("Goal"
     :induct (s14-fetch-scratch-sites-match-their-arguments sites)
     :in-theory (enable s14-fetch-scratch-sites-match-their-arguments member-equal)))))

(defthmd s14-fitted-fetch-mask-selects-only-scratch-banks-named-by-original-operands
  (let* ((mask (s14-fetch-table-mask site layer))
         (sources (cddr (nth (car site) *s14-pc-insns*)))
         (src (s14-scheduled-scratch-argument bank sources)))
    (implies (and (member-equal site *s14-effect-fetch-sites*)
                  (or (equal layer 0) (equal layer 4))
                  (assoc-eq bank acl2::*s14-scratch-layout*))
      (and (not (logbitp (s14-scheduled-scratch-strobe-bit bank t) mask))
           (implies (logbitp (s14-scheduled-scratch-strobe-bit bank nil) mask)
                    (and (equal (car src) bank) (member-equal src sources))))))
  :hints (("Goal"
    :use ((:instance s14-all-listed-fetch-sites-obey-their-scratch-template
             (sites *s14-effect-fetch-sites*))
          (:instance s14-checked-scratch-mask-facts-at-one-bank
             (layout acl2::*s14-scratch-layout*) (dst nil)
             (mask (s14-fetch-table-mask site layer))
             (sources (cddr (nth (car site) *s14-pc-insns*)))))
    :in-theory (union-theories '(s14-fetch-mask-agrees-with-every-scratch-operand
          (:e s14-fetch-scratch-sites-match-their-arguments) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defund s14-store-mask-agrees-with-the-scratch-destination (pc upperp)
   (let ((idx (nth (if upperp 2 1) (s14-effect-store-site pc))))
     (s14-scheduled-scratch-mask-obeys-template-p acl2::*s14-scratch-layout*
       (s14-effect-store-one-hot idx) nil (cadr (nth pc *s14-pc-insns*))))))

(local
 (defun s14-store-scratch-sites-match-their-destinations (pcs)
   (if (endp pcs) t
     (and (s14-store-mask-agrees-with-the-scratch-destination (car pcs) nil)
          (s14-store-mask-agrees-with-the-scratch-destination (car pcs) t)
          (s14-store-scratch-sites-match-their-destinations (cdr pcs))))))

(local (assert-event (s14-store-scratch-sites-match-their-destinations
                     (reverse (s14-native-enable-site-range 104)))))

(local
 (defthmd s14-all-listed-store-sites-obey-their-scratch-template
   (implies (and (member-equal pc pcs) (booleanp upperp)
                 (s14-store-scratch-sites-match-their-destinations pcs))
     (s14-store-mask-agrees-with-the-scratch-destination pc upperp))
   :hints (("Goal"
     :induct (s14-store-scratch-sites-match-their-destinations pcs)
     :in-theory (enable s14-store-scratch-sites-match-their-destinations member-equal booleanp)))))

(defthmd s14-fitted-store-mask-selects-the-original-scratch-destination
  (let* ((dst (cadr (nth pc *s14-pc-insns*)))
         (mask (s14-effect-store-one-hot (nth (if upperp 2 1) (s14-effect-store-site pc)))))
    (implies (and (member-equal pc (reverse (s14-native-enable-site-range 104)))
                  (booleanp upperp) (assoc-eq bank acl2::*s14-scratch-layout*))
      (and (not (logbitp (s14-scheduled-scratch-strobe-bit bank nil) mask))
           (iff (logbitp (s14-scheduled-scratch-strobe-bit bank t) mask)
                (and dst (equal (car dst) bank))))))
  :hints (("Goal"
    :use ((:instance s14-all-listed-store-sites-obey-their-scratch-template
             (pcs (reverse (s14-native-enable-site-range 104))))
          (:instance s14-checked-scratch-mask-facts-at-one-bank
             (layout acl2::*s14-scratch-layout*) (sources nil)
             (dst (cadr (nth pc *s14-pc-insns*)))
             (mask (s14-effect-store-one-hot (nth (if upperp 2 1) (s14-effect-store-site pc))))))
    :in-theory (union-theories '(s14-store-mask-agrees-with-the-scratch-destination
          (:e s14-store-scratch-sites-match-their-destinations)
          s14-scheduled-scratch-argument (:e endp) (:e booleanp)
          (:e s14-native-enable-site-range) (:e reverse) (:e member-equal) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
