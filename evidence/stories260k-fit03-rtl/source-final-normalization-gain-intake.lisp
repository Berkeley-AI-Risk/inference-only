(in-package "SV")
(include-book "source-final-normalization-gain-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-intake-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-activation-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-product-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-wide-product-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defun s03-the-released-final-gains-fit-p (count)
  (if (zp count) t
    (and (signed-byte-p 10 (nth (1- count) (s03-reference-final-normalization-gains)))
         (s03-the-released-final-gains-fit-p (1- count))))))

(local (defthmd s03-the-fitted-ten-bit-range-check-covers-all-trained-final-gain-lanes
  (s03-the-released-final-gains-fit-p 64)
  :hints (("Goal" :in-theory (union-theories '((:e s03-the-released-final-gains-fit-p)) (theory 'minimal-theory))))))

(local (defthmd s03-each-lane-of-a-checked-gain-prefix-has-the-physical-signed-width
  (implies (and (s03-the-released-final-gains-fit-p count) (natp lane) (< lane (nfix count)))
    (signed-byte-p 10 (nth lane (s03-reference-final-normalization-gains))))
  :hints (("Goal"
           :induct (s03-the-released-final-gains-fit-p count)
           :in-theory (e/d (s03-the-released-final-gains-fit-p) (s03-reference-final-normalization-gains signed-byte-p))))))

(local (defthmd s03-the-gain-reference-read-accesses-the-pinned-final-weight-lane
  (equal (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape)
         (ifix (nth lane (s03-reference-final-normalization-gains))))
  :hints (("Goal"
           :in-theory (e/d (acl2::tp-read s03-reference-final-normalization-gains nth)
                           ((:e s03-reference-final-normalization-gains)
                            acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))))))

(defthmd s03-the-trained-final-gains-fit-the-signed-fitted-port
  (implies (unsigned-byte-p 6 lane)
    (signed-byte-p 10 (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape)))
  :hints (("Goal"
           :use (s03-the-fitted-ten-bit-range-check-covers-all-trained-final-gain-lanes
                 (:instance s03-each-lane-of-a-checked-gain-prefix-has-the-physical-signed-width (count 64))
                 s03-the-gain-reference-read-accesses-the-pinned-final-weight-lane)
           :in-theory (e/d (unsigned-byte-p integer-range-p signed-byte-p)
                           (acl2::tp-read s03-reference-final-normalization-gains
                            acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
           :do-not-induct t)))

(local (defthmd s03-the-physical-gain-fetch-coordinates-are-the-measured-cursor-and-live-ports
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 94 0 lane 0 0 0 pos pos))
                (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) '(94 0 1)))
    (equal (s03-measured-paths *s03-weight-address-control-input-paths* pre)
           (list 94 0 lane 0 0 1 (s03-head-contact "token_operand" pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(defthm stories260k-fit03-the-released-gain-intake-supplies-the-physical-activation-and-trained-gain-to-the-multiplier
  (b* (((mv after-fetch fetch &) (s03-trained-work-edge prior fetch-pin))
       ((mv after-wait waiting &) (s03-trained-work-edge after-fetch wait-pin))
       (issue (mv-nth 1 (s03-trained-work-edge after-wait issue-pin)))
       (entry (list 1 0 94 0 lane 0 0 0 pos pos))
       (issue-cursor (list 1 0 94 2 lane 0 0 0 pos pos))
       (gain (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (unsigned-byte-p 6 lane) (signed-byte-p 16 x)
                  (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))
      (and (equal (s03-pre-head-saved-cursor after-wait) issue-cursor)
           (s14-progress-domain issue-cursor)
           (s03-wide-reference-operands-fit-p 5 x gain 0)
           (s03-wide-product-argument-words-p issue 5 (loghead 64 x) (loghead 64 gain) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-two-released-final-normalization-intake-clocks-reach-issue-with-the-measured-fetch-coordinates
                            (pc 94) (common (s260-source-configuration)))
                 (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (pins fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-the-physical-gain-fetch-coordinates-are-the-measured-cursor-and-live-ports
                            (pre (mv-nth 1 (s03-trained-work-edge prior fetch-pin))))
                 (:instance stories260k-fit03-the-trained-final-gain-fetch-and-hold-deliver-the-reference-coefficient-to-the-physical-issue-clock
                            (column 0) (token (s03-head-contact "token_operand" (mv-nth 1 (s03-trained-work-edge prior fetch-pin)))))
                 (:instance stories260k-fit03-the-final-square-and-gain-fetch-clocks-deliver-the-selected-saved-activation-to-issue
                            (pc 94) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-released-final-normalization-wide-product-clock-establishes-the-live-slot-controls
                            (pc 94) (age 2) (pins issue-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-trained-work-edge
                                      (mv-nth 0 (s03-trained-work-edge prior fetch-pin)) wait-pin))))
                 s03-the-trained-final-gains-fit-the-signed-fitted-port
                 (:instance stories260k-fit03-the-final-square-bias-and-gain-issue-buses-supply-fitted-reference-product-operands
                            (env (s03-source-edge-environment
                                   (mv-nth 0 (s03-trained-work-edge
                                             (mv-nth 0 (s03-trained-work-edge prior fetch-pin)) wait-pin))
                                   issue-pin (s260-source-configuration)))
                            (gain (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape))
                            (sum 0) (acc 0)))
           :in-theory (union-theories '(s03-trained-work-edge s03-normalization-product-reference-inputs
                                        s03-normalization-product-fetched-operands-p bitops::unsigned-byte-p-of-loghead
                                        (:e nfix) (:e member-equal) (:e equal) (:e signed-byte-p)
                                        (:e unsigned-byte-p) (:e <) (:e loghead) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
