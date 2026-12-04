; The actual prefetch at either lookup reads a scalar proven initialized by
; the literal source plan. A running age-one slot comes from that prefetch.
(in-package "SV")

(include-book "native-joint-exp-fetch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-source-ready" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-decode" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-service-owner-exclusive" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local
 (defthmd s14-literal-exp-sites-have-the-single-original-a-argument
   (let ((pc (nth 2 (m5d-vg-cursor-view prior))))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (or (equal pc 48) (equal pc 76)))
       (equal (cddar (acl2::s14-cold-current-decode ref)) '((:a)))))
   :hints (("Goal"
     :use (s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
           (:instance s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
             (rx (cadr pins))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
           s14-scratch-reached-cursor-agrees s14-scratch-board-instruction
           car-cons cdr-cons nth (:e zp) (:e nth) (:e car) (:e cdr) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-the-literal-aligned-lookup-plan-marks-the-original-a-cell
  (let ((pc (nth 2 (m5d-vg-cursor-view prior))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-original-service-cold-state-p ref marks)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal pc 48) (equal pc 76)))
      (acl2::s14-word-defined '(:a) marks)))
  :hints (("Goal"
    :use (s14-literal-exp-sites-have-the-single-original-a-argument
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance s14-running-original-service-marks-each-current-ordinary-operand (arg '(:a))))
    :in-theory (union-theories '(acl2::m5ds-exclusive-reference-owner-p acl2::tp-address
          acl2::tp-indices true-listp member-equal (:e acl2::s14-outside-scratch)
          (:e consp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-active-engine-age-one-next-state-keeps-the-prefetch-instruction
   (let ((next (mv-nth 0 (acl2::tp-engine rom ref))))
     (implies (equal (acl2::tp-get :age next) 1)
       (and (equal (nfix (acl2::tp-get :age ref)) 0)
            (equal (acl2::tp-get :plan next) (acl2::tp-get :plan ref))
            (equal (acl2::tp-get :index next) (acl2::tp-get :index ref))
            (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
            (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref)))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply acl2::tp-slot
          s14-m1-state-field-of-update zp (:t nfix) mv-nth (:e mv-nth)
          (:e zp) (:e equal) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-original-live-age-one-state-follows-the-same-instruction-age-zero
  (let ((next (acl2::m5ds-next pins edge rom ref)))
    (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                  (consp (acl2::tp-get :plan next))
                  (equal (acl2::tp-get :age next) 1))
      (and (equal (acl2::m5ds-phase pins ref) :run)
           (equal (nfix (acl2::tp-get :age ref)) 0)
           (equal (acl2::s14-cold-current-decode next) (acl2::s14-cold-current-decode ref))
           (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
           (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref)))))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run)
            (equal (acl2::m5ds-phase pins ref) :launch))
    :use ((:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref))
          (:instance s14-active-engine-age-one-next-state-keeps-the-prefetch-instruction
            (ref (acl2::m5ds-serial-prepared (cadr pins) ref))))
    :in-theory (union-theories '(acl2::m5ds-phase acl2::m5d-reference-cursor
          acl2::s14-cold-current-decode acl2::m5ds-serial-preparation-preserves-original-engine-registers
          acl2::nfix-when-natp (:e member-equal) member-equal (:e car) (:e cdr) (:e consp)
          (:e equal) (:e nfix) (:e natp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
