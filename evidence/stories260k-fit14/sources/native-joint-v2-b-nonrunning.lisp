; A legal nonrunning sample extends the B latch history without an operand read.
(in-package "SV")

(include-book "native-joint-retained-b-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-service-cases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-nonrunning-pins-retain-the-known-literal-b-history
  (b* (((list & & & & ref & & & & & &) prefix)
       (rst (car pins)) (rx (cadr pins)))
    (implies (and (bitp rst) (bitp rx)
                  (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (not (equal (acl2::m5ds-phase pins ref) :run))
                  (s14-v2-prefix-retains-known-b-p powerup prefix))
      (s14-v2-prefix-retains-known-b-p powerup (s14-v2-prefix-clock bank pins rom prefix))))
  :hints (("Goal"
    :use (s14-selected-b-on-the-current-literal-pin-extends-the-same-retained-history
          (:instance s14-reset-clear-step-and-parked-service-hold-the-nine-scalar-cells-and-operand-latches
             (bank :b) (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-retained-b-enable-is-the-measured-scalar-b-read
             (prior (car prefix)) (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p (:e assoc-equal) (:e equal) (:e bitp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
