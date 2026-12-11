(in-package "SV")
(include-book "source-final-normalization-root-control-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-root-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-complete-released-final-root-slot-writes-the-integer-root-of-its-physical-saved-radicand
  (b* ((before (s03-service-state-after-pins work prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before retire-pin common)))
       (cold (s14-root-cold iter shift remn root value fault))
       (entry (list 1 0 93 0 lane 0 0 0 pos pos))
       (end (list 1 0 94 0 0 0 0 0 pos pos))
       (result (acl2::tp-value :isqrt (list (list :immediate radicand)))))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (len work) 127) (unsigned-byte-p 6 probe)
                  (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p 0 prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) cold))
      (and (equal (nth 1 (s03-normalization-scalars t next)) result)
           (equal (s03-head-contact "result" retire) result)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-uncancelled-final-root-prefix-reaches-its-physical-age-and-mathematical-state
                            (age 0) (pins work))
                 (:instance s03-the-released-final-root-pre-edge-decodes-the-exact-input-gates
                            (age 127) (prior (s03-service-state-after-pins work prior common)) (pins retire-pin))
                 (:instance stories260k-fit03-a-released-final-root-edge-preserves-the-radicand-and-advances-the-engine-and-physical-cursor
                            (age 127) (prior (s03-service-state-after-pins work prior common)) (pins retire-pin))
                 (:instance stories260k-fit03-the-final-root-retirement-writes-the-exact-reference-integer-root-to-the-physical-den-register
                            (rad radicand) (prior (s03-service-state-after-pins work prior common)) (pins retire-pin))
                 (:instance stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word
                            (pc 93) (age 127) (prior (s03-service-state-after-pins work prior common)) (pins retire-pin)))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor
                                        s14-root-slot-state member-equal nth car-cons cdr-cons cons-equal
                                        (:e natp) (:e bitp) (:e equal) (:e binary-+) (:e <) (:e zp) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
