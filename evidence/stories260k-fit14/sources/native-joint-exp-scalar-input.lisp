; After the age-zero fetch of an initialized A cell, the next original
; lookup clock has the defined 64-bit physical operand needed by EXP.
(in-package "SV")

(include-book "native-joint-exp-prefetch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-exp-request" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defun s14-only-original-exp-sites-below-p (n)
   (if (zp n) t
     (let ((pc (1- n)))
       (and (implies (equal (car (nth pc *s14-pc-insns*)) :lut)
                (or (equal pc 48) (equal pc 76)))
            (s14-only-original-exp-sites-below-p pc))))))

(local (assert-event (s14-only-original-exp-sites-below-p 104)))

(local
 (defthmd s14-checked-original-exp-site-at-any-legal-pc
   (implies (and (natp pc) (natp n) (< pc n)
                 (s14-only-original-exp-sites-below-p n)
                 (equal (car (nth pc *s14-pc-insns*)) :lut))
     (or (equal pc 48) (equal pc 76)))
   :hints (("Goal" :induct (s14-only-original-exp-sites-below-p n)
     :in-theory (e/d (s14-only-original-exp-sites-below-p) (nth)))
    ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-equal-decoded-instructions-have-the-same-operation
   (implies (equal left right) (equal (caar left) (caar right)))
   :hints (("Goal" :in-theory (theory 'minimal-theory)))))

(local
 (defthmd s14-equal-instruction-field-has-the-same-operation
   (implies (equal (car decoded) ins) (equal (caar decoded) (car ins)))
   :hints (("Goal" :in-theory (theory 'minimal-theory)))))

(local
 (defthmd s14-coordinates-pick-the-original-clock-operation
   (let* ((block (acl2::m5d-source-block pc ell pos))
          (decoded (acl2::tp-decode block (acl2::m5d-pc-index pc ell pos i j k))))
     (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
       (equal (caar decoded) (acl2::m5d-clock-source-op pc ell pos))))
   :hints (("Goal"
     :use ((:instance acl2::m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position
              (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
              (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
           (:instance s14-equal-decoded-instructions-have-the-same-operation
              (left (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                          (acl2::m5d-pc-index pc ell pos i j k)))
              (right
               (list (nth (acl2::m5d-within-block pc) (cadr (acl2::m5d-source-block pc ell pos)))
                     (list* (cons 'acl2::ell ell) (cons 'acl2::pos pos)
                            (acl2::m5d-loop-bindings (car (acl2::m5d-source-block pc ell pos)) i j k))))))
     :in-theory (union-theories '(acl2::m5d-clock-source-op car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-coordinates-pick-the-original-fitted-template-operation
   (let ((decoded (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                       (acl2::m5d-pc-index pc ell pos i j k))))
     (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
       (equal (caar decoded) (car (nth pc *s14-pc-insns*)))))
   :hints (("Goal"
     :use (s14-literal-original-live-decode-matches-the-fitted-instruction-and-address-counters
           (:instance s14-equal-instruction-field-has-the-same-operation
             (decoded (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                         (acl2::m5d-pc-index pc ell pos i j k)))
             (ins (nth pc *s14-pc-insns*))))
     :in-theory (theory 'minimal-theory)
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-running-original-lookup-opcode-is-the-fitted-template-operation
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (ell (nth 7 view)) (pos (nth 8 view)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (natp pc) (< pc 104)
           (equal (caar (acl2::s14-cold-current-decode ref))
                  (car (nth pc *s14-pc-insns*)))
           (equal (caar (acl2::s14-cold-current-decode ref))
                  (acl2::m5d-clock-source-op pc ell pos)))))
  :hints (("Goal"
    :use (s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-joint-running-service-reference-decodes-the-current-fitted-coordinate
          (:instance s14-equal-decoded-instructions-have-the-same-operation
            (left (acl2::s14-cold-current-decode ref))
            (right (acl2::tp-decode (acl2::m5d-source-block (nth 2 (m5d-vg-cursor-view prior))
                          (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior)))
                      (acl2::m5d-pc-index (nth 2 (m5d-vg-cursor-view prior))
                          (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))
                          (nth 4 (m5d-vg-cursor-view prior)) (nth 5 (m5d-vg-cursor-view prior))
                          (nth 6 (m5d-vg-cursor-view prior))))))
          (:instance s14-coordinates-pick-the-original-clock-operation
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-coordinates-pick-the-original-fitted-template-operation
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-live-original-exp-operand-known-p (prior ref)
  (implies (and (consp (acl2::tp-get :plan ref))
                (equal (acl2::tp-get :age ref) 1)
                (equal (caar (acl2::s14-cold-current-decode ref)) :lut))
    (integerp (s14-scalar-actual-word :a t prior))))

(defund s14-live-original-exp-operand-bits-match-p (prior ref rom)
  (implies (and (consp (acl2::tp-get :plan ref))
                (equal (acl2::tp-get :age ref) 1)
                (equal (caar (acl2::s14-cold-current-decode ref)) :lut))
    (equal (s14-scalar-actual-word :a t prior)
           (loghead 64 (acl2::tp-read '(:a) (acl2::tp-get :ram ref)
                           rom (acl2::tp-get :tape ref))))))

(defthmd s14-running-lookup-request-has-the-original-a-bits-from-its-prefetch
  (let* ((next-ref (acl2::m5ds-next pins edge rom ref))
         (next (s14-public-native-high prior (car pins) (cadr pins))))
    (implies (and (bitp (cadr pins))
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-original-service-cold-state-p ref marks)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-native-defined-scalar-agrees :a marks prior
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))
      (s14-live-original-exp-operand-bits-match-p next next-ref rom)))
  :hints (("Goal"
    :use (s14-original-live-age-one-state-follows-the-same-instruction-age-zero
          s14-running-original-lookup-opcode-is-the-fitted-template-operation
          s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          (:instance s14-checked-original-exp-site-at-any-legal-pc (n 104)
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          s14-the-literal-aligned-lookup-plan-marks-the-original-a-cell
          s14-aligned-age-zero-exp-captures-the-original-defined-a-operand
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-live-original-exp-operand-bits-match-p s14-joint-public-and-storage-alignment
          (:e s14-only-original-exp-sites-below-p) (:type-prescription acl2::loghead-type)
          (:e natp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-running-lookup-issue-has-the-defined-original-a-from-its-prefetch
  (let* ((next-ref (acl2::m5ds-next pins edge rom ref))
         (next (s14-public-native-high prior (car pins) (cadr pins))))
    (implies (and (bitp (cadr pins))
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-original-service-cold-state-p ref marks)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-native-defined-scalar-agrees :a marks prior
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))
      (s14-live-original-exp-operand-known-p next next-ref)))
  :hints (("Goal"
    :use (s14-running-lookup-request-has-the-original-a-bits-from-its-prefetch)
    :in-theory (union-theories '(s14-live-original-exp-operand-bits-match-p
          s14-live-original-exp-operand-known-p
          (:type-prescription acl2::loghead-type))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-a-live-original-exp-operand-supplies-every-reached-fitted-request
  (let* ((rst (car pins)) (rx (cadr pins)) (env (s14-public-native-base rst rx prior)))
    (implies (and (bitp rst) (bitp rx) (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-live-original-exp-operand-known-p prior ref)
                  (equal (svex-eval (s14-exp-native-next-request) env) 1))
      (integerp (s14-scalar-actual-word :a t prior))))
  :hints (("Goal"
    :use (s14-from-alignment-each-actual-exp-request-belongs-to-the-original-age-one-lookup
          s14-running-original-lookup-opcode-is-the-fitted-template-operation
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-live-original-exp-operand-known-p acl2::m5ds-exclusive-reference-owner-p
          true-listp (:e consp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
