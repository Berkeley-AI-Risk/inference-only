(in-package "SV")
(include-book "source-sampled-live-sampler-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defun s03-numeric-frame-induct (index names values saved written)
  (if (or (zp index) (endp names))
      (list values saved written)
    (s03-numeric-frame-induct (1- index) (cdr names)
                              (if (member-equal (car names) written) (cdr values) values)
                              (cdr saved) written))))

(local (defthmd s03-keeping-sampler-field-projects-its-numeric-register
  (implies (and (natp index) (< index (len names)) (not (member-equal (nth index names) written)))
    (equal (nth index (s03-sampler-apply-field-updates names written values saved))
           (nth index saved)))
  :hints (("Goal"
           :induct (s03-numeric-frame-induct index names values saved written)
           :in-theory (enable s03-sampler-apply-field-updates len nth)))))

(make-event
  (b* ((next '(s03-live-sampler-edge saved))
       (written '(s03-live-sampler-written-fields (car saved)))
       (names '*s03-sampler-storage-names*)
       (updates `(s03-select-sampler-field-expressions ,written ,names ,next))
       (fields '(2 3 7 8 9))
       (instances (loop$ for index in fields collect
                    `(:instance s03-keeping-sampler-field-projects-its-numeric-register
                                (index ,index) (names ,names) (written ,written) (values ,updates)))))
    `(defthmd s03-the-active-local-sampler-retains-the-maximum-and-the-numeric-fields-its-phase-does-not-update
       (let ((phase (car saved)))
         (implies (and (s03-typed-sampler-registers-p saved)
                       (member-equal phase '(1 2 3 4 5 6 7 8 9)))
           (and (equal (nth 3 ,next) (nth 3 saved))
                (implies (not (equal phase 4)) (equal (nth 7 ,next) (nth 7 saved)))
                (implies (not (member-equal phase '(6 7))) (equal (nth 9 ,next) (nth 9 saved)))
                (implies (not (member-equal phase '(7 9)))
                  (and (equal (nth 2 ,next) (nth 2 saved)) (equal (nth 8 ,next) (nth 8 saved)))))))
       :hints (("Goal"
                :use ((:instance s03-reconstruct-live-sampler-clock-from-its-written-fields
                                 (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                      ,@instances)
                :in-theory (union-theories '(s03-live-sampler-edge s03-typed-sampler-registers-p
                                             (:e s03-live-sampler-written-fields) (:e nth) (:e len) (:e <)
                                             member-equal (:e natp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))

(local (defthmd s03-updating-a-reference-sampler-register-keeps-other-numeric-fields
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal field key) value (acl2::tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(local (defthmd s03-the-reference-sampler-clock-only-updates-the-numeric-fields-used-by-its-phase
  (b* ((next (mv-nth 0 (acl2::ts-sample-clock rom sampled)))
       (phase (acl2::tp-get :phase sampled)))
    (and (equal (acl2::tp-get :maximum next) (acl2::tp-get :maximum sampled))
         (implies (not (equal phase :sum)) (equal (acl2::tp-get :total next) (acl2::tp-get :total sampled)))
         (implies (not (member-equal phase '(:draw-rot :multiply)))
           (equal (acl2::tp-get :target next) (acl2::tp-get :target sampled)))
         (implies (not (member-equal phase '(:multiply :cross)))
           (and (equal (acl2::tp-get :prefix next) (acl2::tp-get :prefix sampled))
                (equal (acl2::tp-get :selected next) (acl2::tp-get :selected sampled))))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update acl2::ts-write-row acl2::tp-reply
                                        s03-updating-a-reference-sampler-register-keeps-other-numeric-fields
                                        mv-nth member-equal car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((next '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (fields '(:maximum :total :target :prefix :selected))
       (transport (loop$ for field in fields collect
                    `(:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                                (acl2::pins pins) (acl2::edge edge) (acl2::rom rom)
                                (acl2::s sampled) (acl2::field ,field)))))
    `(defthmd s03-the-released-reference-sampler-pin-retains-the-maximum-and-unused-numeric-fields
       (b* ((phase (acl2::tp-get :phase sampled)))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled)) phase
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
           (and (equal (acl2::tp-get :maximum ,next) (acl2::tp-get :maximum sampled))
                (implies (not (equal phase :sum)) (equal (acl2::tp-get :total ,next) (acl2::tp-get :total sampled)))
                (implies (not (member-equal phase '(:draw-rot :multiply)))
                  (equal (acl2::tp-get :target ,next) (acl2::tp-get :target sampled)))
                (implies (not (member-equal phase '(:multiply :cross)))
                  (and (equal (acl2::tp-get :prefix ,next) (acl2::tp-get :prefix sampled))
                       (equal (acl2::tp-get :selected ,next) (acl2::tp-get :selected sampled)))))))
       :hints (("Goal"
                :use (s03-the-reference-sampler-clock-only-updates-the-numeric-fields-used-by-its-phase ,@transport)
                :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
