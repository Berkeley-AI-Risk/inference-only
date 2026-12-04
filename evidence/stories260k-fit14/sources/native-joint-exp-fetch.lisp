; The first fetch at either original EXP site captures the real A cell.
(in-package "SV")

(include-book "native-joint-scheduled-port-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-strobes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-exp-age-zero-has-no-indexed-source-selection
   (implies (or (equal pc 48) (equal pc 76))
     (and (s14-fetch-selected-field-known-p pc 0 env)
          (equal (s14-fetch-bank-at-board-cut pc 0 env) 0)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-selected-field-known-p
          s14-fetch-bank-at-board-cut (:e s14-effect-fetch-bank-family)
          (:e s14-effect-fetch-bank-index) (:e equal) s14-event-routed-eval-int)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-age-zero-observer-row-reads-a
   (implies (and (or (equal pc 48) (equal pc 76)) (or (equal layer 0) (equal layer 4)))
     (let ((mask (s14-fetch-table-mask (list pc 0 0) layer)))
       (and (natp mask) (equal (logbit (s14-scheduled-scratch-strobe-bit :a nil) mask) 1))))
   :hints (("Goal"
     :in-theory (union-theories '((:e s14-fetch-table-mask)
          (:e s14-scheduled-scratch-strobe-bit) (:e logbit) (:e natp) (:e equal)
          (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-age-zero-exp-reads-the-actual-scalar-a-port
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior)))
    (implies (and (bitp rx) (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (equal (nth 3 view) 0) (or (equal (nth 2 view) 48) (equal (nth 2 view) 76)))
       (equal (car (s14-scalar-clock-word :a prior 1 rx)) 1)))
  :hints (("Goal"
    :use ((:instance s14-exp-age-zero-has-no-indexed-source-selection
              (pc (nth 2 (m5d-vg-cursor-view prior)))
              (env (s14-public-native-base 1 (cadr pins) prior)))
          s14-aligned-running-fetch-clock-has-the-original-instruction-mask
          (:instance s14-exp-age-zero-observer-row-reads-a
              (pc (nth 2 (m5d-vg-cursor-view prior)))
              (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          (:instance s14-a-binary-observed-storage-mask-supplies-the-actual-scalar-port-strobes
              (bank :a) (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-fetch-determined-site
          (:e assoc-equal) (:e equal) (:e natp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-age-zero-exp-captures-the-original-defined-a-operand
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (implies (and (bitp rx) (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (equal (nth 3 view) 0) (or (equal (nth 2 view) 48) (equal (nth 2 view) 76))
                  (acl2::s14-word-defined '(:a) marks)
                  (s14-native-defined-scalar-agrees :a marks prior ram rom tape))
      (equal (s14-scalar-actual-word :a t (s14-public-native-high prior 1 rx))
             (loghead 64 (acl2::tp-read '(:a) ram rom tape)))))
  :hints (("Goal"
    :use (s14-aligned-age-zero-exp-reads-the-actual-scalar-a-port
          (:instance s14-an-enabled-defined-native-scalar-fetch-copies-the-original-model-cell
            (bank :a) (rst 1) (rx (cadr pins))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '((:e s14-scalar-m1-width) (:e assoc-equal) (:e equal) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
