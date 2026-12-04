(in-package "SV")

(include-book "native-fetch-reached-all-banks" :dir :fit14-fetch-data :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-initialized-operand" :dir :fit14-fetch-data :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-cursor" :dir :fit14-fetch-data :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defun s14-ordinary-clock-argument (bank pc)
  (car (s14-fetch-operands-of-bank bank (cddr (nth pc *s14-pc-insns*)))))

(local
 (defun s14-ordinary-clock-checked-banks-p (banks pc)
   (if (endp banks) t
     (let* ((bank (car banks))
            (arg (s14-ordinary-clock-argument bank pc)))
       (and (not (member-eq bank (s14-operand-fetch-banks-at-age pc 1)))
            (implies (member-eq bank (s14-operand-fetch-banks-at-age pc 0))
              (and (consp arg) (equal (car arg) bank)
                   (member-equal arg (cddr (nth pc *s14-pc-insns*)))
                   (implies (assoc-eq bank *s14-physical-scalar-registers*)
                            (equal arg (list bank)))))
            (s14-ordinary-clock-checked-banks-p (cdr banks) pc))))))

(local
 (defun s14-ordinary-clock-checked-program-p (n)
   (if (zp n) t
     (and (s14-ordinary-clock-checked-banks-p *s14-effect-banks* (1- n))
          (s14-ordinary-clock-checked-program-p (1- n))))))

(local (assert-event (s14-ordinary-clock-checked-program-p 104)))

(local
 (defthmd s14-ordinary-clock-read-site-is-in-the-checked-program
   (implies (and (natp pc) (natp n) (< pc n)
                 (s14-ordinary-clock-checked-program-p n))
     (s14-ordinary-clock-checked-banks-p *s14-effect-banks* pc))
   :hints (("Goal" :induct (s14-ordinary-clock-checked-program-p n)
      :in-theory (e/d (s14-ordinary-clock-checked-program-p)
                      (s14-ordinary-clock-checked-banks-p)))
     ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-ordinary-clock-read-bank-is-in-the-checked-site
   (let ((arg (s14-ordinary-clock-argument bank pc)))
     (implies (and (member-equal bank banks) (s14-ordinary-clock-checked-banks-p banks pc))
       (and (not (member-equal bank (s14-operand-fetch-banks-at-age pc 1)))
            (implies (member-equal bank (s14-operand-fetch-banks-at-age pc 0))
              (and (consp arg) (equal (car arg) bank)
                   (member-equal arg (cddr (nth pc *s14-pc-insns*)))
                   (implies (assoc-eq bank *s14-physical-scalar-registers*)
                            (equal arg (list bank))))))))
   :hints (("Goal" :induct (len banks)
     :in-theory (union-theories '((:induction len) s14-ordinary-clock-checked-banks-p
                  member-equal endp car-cons cdr-cons (:e equal) (:e consp))
                  (theory 'minimal-theory))))))

(defthm s14-ordinary-fetch-schedule-selects-the-original-age-zero-argument
  (let ((arg (s14-ordinary-clock-argument bank pc)))
    (implies (and (natp pc) (< pc 104) (member-eq bank *s14-effect-banks*)
                  (or (equal age 0) (equal age 1))
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age)))
      (and (equal age 0) (consp arg) (equal (car arg) bank)
           (member-equal arg (cddr (nth pc *s14-pc-insns*)))
           (implies (assoc-eq bank *s14-physical-scalar-registers*)
                    (equal arg (list bank))))))
  :rule-classes nil
  :hints (("Goal"
    :use ((:instance s14-ordinary-clock-read-site-is-in-the-checked-program (n 104))
          (:instance s14-ordinary-clock-read-bank-is-in-the-checked-site (banks *s14-effect-banks*)))
    :in-theory (union-theories '((:e s14-ordinary-clock-checked-program-p)
          (:e natp) (:e equal) (:e member-equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthm s14-ordinary-fetch-running-decode-selects-the-literal-source
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view))
       (age (nfix (acl2::tp-get :age ref)))
       (arg (s14-ordinary-clock-argument bank pc))
       (dec (acl2::s14-cold-current-decode ref)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (or (equal age 0) (equal age 1))
                  (member-eq bank *s14-effect-banks*)
                  (member-eq bank (s14-operand-fetch-banks-at-age pc age)))
      (and (equal age 0) (consp arg) (equal (car arg) bank)
           (member-equal arg (cddar dec))
           (implies (assoc-eq bank *s14-physical-scalar-registers*)
                    (equal arg (list bank))))))
  :rule-classes nil
  :hints (("Goal"
    :use ((:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates (pins (list 1 rx)))
          (:instance s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service (pins (list 1 rx)))
          (:instance s14-ordinary-fetch-schedule-selects-the-original-age-zero-argument
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
          s14-physical-scratch-address-counters-are-the-current-cursor-coordinates)
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-scratch-reached-cursor-agrees
          s14-scratch-board-instruction nth (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-ordinary-fetch-the-old-running-plan-is-a-list
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase pins ref) :run))
     (consp (acl2::tp-get :plan ref)))
   :hints (("Goal"
     :use (s14-joint-running-effect-cursor-and-transaction-are-the-original)
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
            m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
            m5d-active-state-p m5d-canonical-running acl2::m5d-engine-valid)
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthm s14-ordinary-fetch-original-source-has-its-old-definition-mark
  (let ((dec (acl2::s14-cold-current-decode ref)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-original-service-cold-state-p ref marks)
                  (consp arg) (member-equal arg (cddar dec))
                  (member-eq (car arg) *s14-effect-banks*))
      (acl2::s14-word-defined (acl2::tp-address arg (cadr dec)) marks)))
  :rule-classes nil
  :hints (("Goal"
    :use (s14-ordinary-fetch-the-old-running-plan-is-a-list
          s14-running-original-service-marks-each-current-ordinary-operand)
    :in-theory (union-theories '(acl2::s14-outside-scratch member-equal
            (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) car-cons cdr-cons)
         (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthm s14-ordinary-fetch-selected-scratch-key-is-the-real-defined-row
  (b* ((dec (acl2::s14-cold-current-decode ref))
       (key (acl2::tp-address arg (cadr dec)))
       (probe (s14-flat-address key))
       (bank (car arg))
       (rx (cadr pins)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (member-equal arg (cddar dec)))
      (and (natp probe) (s14-scratch-address-keyp key)
           (equal (s14-scratch-logical-port-address bank nil prior rx) probe)
           (implies (s14-joint-defined-scratch-p bank probe rom (acl2::tp-get :tape ref)
                      prior phase ref marks defined)
                    (member-equal probe defined)))))
  :rule-classes nil
  :hints (("Goal"
    :use (s14-aligned-running-state-proves-the-fitted-scratch-address-domain
          s14-aligned-scratch-address-is-the-literal-original-service-key
          s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
          s14-current-original-ordinary-operand-has-a-defined-fitted-row
          (:instance s14-selected-original-scratch-argument-supplies-an-in-bounds-physical-port-address
            (bank (car arg)) (wr nil) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-scratch-reached-cursor-agrees s14-scratch-logical-rowp
          (:e booleanp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-ordinary-fetch-argument-has-a-key-in-tp-args
   (implies (and (consp arg) (member-equal arg operands))
            (assoc-equal (acl2::tp-address arg env)
                         (acl2::tp-args operands env ram rom tape)))
   :hints (("Goal" :induct (len operands)
        :in-theory (e/d (acl2::tp-args member-equal assoc-equal)
                        (acl2::tp-address acl2::tp-read acl2::tp-index))))))

(local
 (defthmd s14-ordinary-fetch-scalar-key-stays-in-appended-arguments
   (implies (assoc-equal key args)
            (assoc-equal key (append args late)))
   :hints (("Goal" :induct (len args)))))

(defthmd s14-ordinary-fetch-scalar-key-is-its-bank
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
     (equal (acl2::tp-address (list bank) env) (list bank)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-address acl2::tp-indices assoc-equal
             car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal) (:e endp))
        (theory 'minimal-theory))
     :do-not-induct t)))

(defthm s14-ordinary-fetch-scalar-singleton-is-an-original-inflight-key
  (let ((dec (acl2::s14-cold-current-decode ref)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (member-equal (list bank) (cddar dec)))
      (assoc-equal (list bank) (cadr (acl2::m5d-inflight rom ref)))))
  :rule-classes nil
  :hints (("Goal"
    :use ((:instance s14-ordinary-fetch-argument-has-a-key-in-tp-args
            (arg (list bank)) (operands (cddar (acl2::s14-cold-current-decode ref)))
            (env (cadr (acl2::s14-cold-current-decode ref)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(acl2::m5d-inflight acl2::s14-cold-current-decode
           acl2::tp-transaction s14-ordinary-fetch-scalar-key-is-its-bank
           s14-ordinary-fetch-scalar-key-stays-in-appended-arguments
           car-cons cdr-cons (:e consp) (:e equal) (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
