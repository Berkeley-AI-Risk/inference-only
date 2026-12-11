(in-package "SV")
(include-book "source-layer-normalization-saturation-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-output-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-layer-saturation-recipe-interprets-the-encoded-quotient-as-signed
  (implies (signed-byte-p 64 quotient)
    (and (s260-fast-needed-p (nth 10 *s14-operation-order*) (loghead 64 quotient) b c d w10 exp)
         (equal (s260-fast-reference (nth 10 *s14-operation-order*) (loghead 64 quotient) b c d w10 exp)
                (acl2::s14-m1-op :sat quotient 0 0))))
  :hints (("Goal"
           :in-theory (enable s260-fast-needed-p s260-fast-reference acl2::s14-m1-op acl2::tp-value
                              bitops::unsigned-byte-p-of-loghead bitops::cancel-loghead-under-logext
                              acl2::logext-identity)))))

(local (defthmd s03-the-layer-rms-write-port-crops-the-encoded-result-to-the-normalized-word-width
  (equal (4vec-zero-ext 16 (loghead 64 result)) (loghead 16 result))
  :hints (("Goal"
           :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec
                              2vec-p 2vec->val bitops::loghead-of-loghead-1)))))

(local (defthmd s03-five-released-layer-work-pins-split-into-the-issued-edge-and-four-quiet-pins
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
    (implies (and (equal (len pins) 5) (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (consp pins) (equal (len (cdr pins)) 4)
           (equal (car (car pins)) 1) (equal (s03-head-contact "cancel" pre) 0)
           (s03-released-uncancelled-core-pin-prefix-p (cdr pins) next common)
           (equal (s03-service-state-after-pins pins prior common)
                  (s03-service-state-after-pins (cdr pins) next common)))))
  :hints (("Goal"
           :cases ((consp pins))
           :use s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
           :expand ((len pins))
           :in-theory (e/d (endp)
                           (s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                            s03-work-edge s03-source-edge-environment s03-head-contact mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-layer-saturation-with-the-physical-quotient-writes-its-signed-normalized-word
  (b* ((entry (list 1 0 pc 2 lane 0 0 ell pos limit))
       (before (s03-service-state-after-pins work prior common))
       (issue (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common))))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before retire-pin common)))
       (normalized (acl2::s14-m1-op :sat quotient 0 0)))
    (implies (and (member-equal pc '(9 66))
                  (equal (car (s14-progress-decode pc pos)) 10)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (signed-byte-p 64 quotient)
                  (equal (s03-head-contact "arg0" issue) (loghead 64 quotient)))
      (and (equal (s03-head-contact "result" retire) (loghead 64 normalized))
           (equal (s03-physical-final-normalization-word probe next)
                  (if (equal probe lane) (loghead 16 normalized)
                    (s03-physical-final-normalization-word probe before)))
           (equal (s03-pre-head-saved-cursor next)
                  (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91)))
           (s14-progress-domain (s03-pre-head-saved-cursor next)))))
  :hints (("Goal"
           :use ((:instance s03-five-released-layer-work-pins-split-into-the-issued-edge-and-four-quiet-pins
                            (pins work))
                 (:instance s03-the-layer-saturation-recipe-interprets-the-encoded-quotient-as-signed
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common)))))
                            (w10 (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common)))))
                            (exp (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common))))))
                 (:instance stories260k-fit03-a-released-simple-pre-head-slot-retires-the-result-of-its-measured-issue-arguments
                            (i lane) (j 0) (k 0) (issue-pin (car work)) (hold-pins (cdr work)))
                 (:instance stories260k-fit03-a-released-fast-prefix-preserves-the-instruction-before-retirement-and-holds-after-issue
                            (age 2) (i lane) (j 0) (k 0) (pins work))
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-advances-the-saved-cursor-without-engine-fault-premises
                            (age 7) (i lane) (j 0) (k 0) (pins retire-pin)
                            (prior (s03-service-state-after-pins work prior common)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 7) (i lane) (j 0) (k 0) (pin retire-pin)
                            (prior (s03-service-state-after-pins work prior common)))
                 (:instance stories260k-fit03-a-layer-rms-clock-writes-only-the-selected-normalized-word-on-saturation-retirement
                            (age 7) (pins retire-pin) (retire 1) (prior (s03-service-state-after-pins work prior common))))
           :in-theory (union-theories '(s03-the-layer-rms-write-port-crops-the-encoded-result-to-the-normalized-word-width
                                        member-equal (:e equal) (:e <) (:e natp) (:e bitp)
                                        (:e binary-+) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
