(in-package "SV")
(include-book "source-trained-weight-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-activation-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-two-layer-gain-instructions-select-the-fixed-multiply-operation
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos) (member-equal pc '(6 63)))
    (equal (car (s14-progress-decode pc pos)) 5))
  :rule-classes nil))

(defund s03-layer-rms-gain-bank (pc)
  (if (equal pc 6) :an :fn))

(local (defthmd s03-the-layer-gain-key-selects-a-trained-coordinate-in-the-reached-layer
  (let ((entry (list 1 0 pc age lane 0 0 ell pos limit))
        (key (s03-pre-head-trained-weight-key pc lane 0 ell token)))
    (implies (and (s14-progress-domain entry) (unsigned-byte-p 6 lane) (member-equal pc '(6 63)))
      (and (equal key (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane))
           (s03-trained-weight-coordinate-p (s03-layer-rms-gain-bank pc) ell 0 lane))))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain s03-pre-head-trained-weight-key s03-layer-rms-gain-bank
                                        s03-trained-weight-coordinate-p unsigned-byte-p integer-range-p natp
                                        nth member-equal car-cons cdr-cons (:e assoc-equal) (:e expt)
                                        (:e zp) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-physical-layer-gain-address-inputs-are-the-measured-cursor-coordinates
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) (list 1 0 pc age lane 0 0 ell pos limit))
    (equal (s03-pre-head-address-bindings pre)
           (pairlis$ *s260-address-variables*
                    (list pc lane 0 0 ell pos (s03-head-contact "token_operand" pre) (s03-head-contact "arg0" pre)))))
  :hints (("Goal"
           :in-theory (e/d (s03-pre-head-address-bindings s03-measured-paths s03-head-contact (:e s260-address-input-paths))
                           (svex-env-lookup))))))

(local (defthmd s03-the-layer-gain-gate-observes-the-pc-age-and-live-memory-contacts
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age lane 0 1 0))
    (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-a-released-layer-gain-clock-advances-the-cursor-and-exposes-its-fetch-cuts
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (end (list 1 0 pc (1+ age) lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(6 63)) (s14-progress-domain cursor) (< age 7)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (unsigned-byte-p 10 lane) (unsigned-byte-p 3 ell)
           (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age lane 0 1 0))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1))
           (equal (s03-pre-head-address-bindings pre)
                  (pairlis$ *s260-address-variables*
                            (list pc lane 0 0 ell pos (s03-head-contact "token_operand" pre)
                                  (s03-head-contact "arg0" pre)))))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
                 s03-the-two-layer-gain-instructions-select-the-fixed-multiply-operation
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (pin pins) (i lane) (j 0) (k 0) (common (s260-source-configuration)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                            (i lane) (j 0) (k 0) (common (s260-source-configuration)))
                 (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (common (s260-source-configuration)))
                 (:instance s03-the-layer-gain-gate-observes-the-pc-age-and-live-memory-contacts
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance s03-the-physical-layer-gain-address-inputs-are-the-measured-cursor-coordinates
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-trained-work-edge member-equal nth len true-listp car-cons cdr-cons
                                        (:e unsigned-byte-p) (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-two-released-layer-gain-intake-clocks-route-the-current-activation-and-trained-coefficient-to-issue
  (b* ((rom (acl2::stories260k-fixed-rom))
       (start (list 1 0 pc 0 lane 0 0 ell pos limit))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane) ram rom tape))
       ((mv fetched fetch &) (s03-trained-work-edge prior fetch-pin))
       ((mv waited wait &) (s03-trained-work-edge fetched wait-pin))
       ((mv & issue &) (s03-trained-work-edge waited issue-pin)))
    (implies (and (member-equal pc '(6 63)) (unsigned-byte-p 6 lane)
                  (s14-progress-domain start) (equal (s03-pre-head-saved-cursor prior) start)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0))
      (and (equal (s03-pre-head-saved-cursor waited) (list 1 0 pc 2 lane 0 0 ell pos limit))
           (s14-progress-domain (list 1 0 pc 2 lane 0 0 ell pos limit))
           (signed-byte-p 16 x) (signed-byte-p 10 gain)
           (equal (s03-head-contact "x_q" issue) (loghead 16 x))
           (equal (s03-head-contact "weight_q" issue) (loghead 10 gain)))))
  :hints (("Goal"
           :use ((:instance s03-a-released-layer-gain-clock-advances-the-cursor-and-exposes-its-fetch-cuts
                            (age 0) (pins fetch-pin))
                 (:instance s03-a-released-layer-gain-clock-advances-the-cursor-and-exposes-its-fetch-cuts
                            (age 1) (pins wait-pin) (prior (mv-nth 0 (s03-trained-work-edge prior fetch-pin))))
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior) (rom (acl2::stories260k-fixed-rom)))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::size 16) (bitops::size1 16)
                            (bitops::i (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-the-layer-gain-key-selects-a-trained-coordinate-in-the-reached-layer
                            (age 0) (token (s03-head-contact "token_operand" (mv-nth 1 (s03-trained-work-edge prior fetch-pin)))))
                 (:instance stories260k-fit03-a-trained-weight-fetch-and-disabled-wait-clock-deliver-the-reference-coefficient-to-issue
                            (column 0) (k 0)
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-trained-work-edge prior fetch-pin))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-trained-work-edge prior fetch-pin)))))
                 (:instance stories260k-fit03-two-layer-square-or-gain-intake-clocks-deliver-the-selected-activation-to-the-physical-issue
                            (common (s260-source-configuration))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-layer-rms-gain-bank member-equal
                                          (:e unsigned-byte-p) nth car-cons cdr-cons (:e nfix) (:e zp) (:e binary-+)
                                          (:e expt) (:e <) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
