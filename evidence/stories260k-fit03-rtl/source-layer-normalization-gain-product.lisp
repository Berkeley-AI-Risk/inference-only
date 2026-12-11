(in-package "SV")
(include-book "source-layer-normalization-gain-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-product-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-product-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-activation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-first-layer-gain-multiply-retirement-advances-to-scale-in-the-same-lane
  (implies (and (unsigned-byte-p 8 pc) (member-equal pc '(6 63))
                (unsigned-byte-p 10 lane) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (equal (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91))
           (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit)))
  :rule-classes nil))

(local (defthmd s03-a-valid-layer-gain-cursor-selects-the-next-slot-in-the-same-lane
  (implies (and (member-equal pc '(6 63)) (s14-progress-domain (list 1 0 pc 0 lane 0 0 ell pos limit)))
    (and (equal (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91))
                (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit))
         (equal (car (s14-progress-decode pc pos)) 5)))
  :hints (("Goal"
           :use (s03-the-first-layer-gain-multiply-retirement-advances-to-scale-in-the-same-lane
                 s03-layer-normalization-products-decode-as-wide-multiply-and-accumulate
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 lane 0 0 ell pos limit))))
           :in-theory (union-theories '(len true-listp nth member-equal car-cons cdr-cons (:e zp) (:e binary-+)
                                        (:e equal) (:e s03-layer-normalization-product-opcode))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-gain-multiply-uses-the-same-model-value-as-the-reference-row
  (equal (acl2::tp-value (nth 5 *s14-operation-order*) (list (list nil x) (list nil w) (list nil 0)))
         (acl2::s14-m1-op :mul x w 0))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s14-m1-op acl2::tp-value nth car-cons cdr-cons
                                        (:e nth) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-eight-clock-layer-gain-window-has-a-nonempty-issue-work-segment
  (implies (equal (len work) 5) (consp work))
  :hints (("Goal" :in-theory (enable len) :cases ((consp work)) :do-not-induct t))))

(local (defthmd s03-a-layer-gain-issue-reads-the-saved-instruction-number
  (equal (s03-head-contact "pc" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
         (caddr (s03-pre-head-saved-cursor prior)))
  :hints (("Goal"
           :use s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-first-layer-gain-multiply-clock-drives-both-reference-operands
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal pc '(6 63)) (equal (s03-head-contact "pc" pre) pc)
                  (signed-byte-p 16 x) (signed-byte-p 10 gain)
                  (equal (s03-head-contact "x_q" pre) (loghead 16 x))
                  (equal (s03-head-contact "weight_q" pre) (loghead 10 gain)))
      (and (s03-wide-reference-operands-fit-p 5 x gain 0)
           (s03-wide-product-argument-words-p pre 5 (loghead 64 x) (loghead 64 gain) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-each-layer-rms-product-issue-carries-encoded-reference-operands
                            (sum 0) (acc 0)))
           :in-theory (union-theories '(member-equal (:e s03-layer-normalization-argument-role) (:e loghead)
                                        s03-normalization-product-fetched-operands-p
                                        s03-normalization-product-reference-inputs car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-layer-gain-clocks-retire-the-reference-activation-times-its-trained-coefficient
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane) ram rom tape))
       (result (acl2::s14-m1-op :mul x gain 0)))
    (implies (and (member-equal pc '(6 63)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape))
      (and (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 result))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                            (common (s260-source-configuration)))
                 (:instance s03-an-eight-clock-layer-gain-window-has-a-nonempty-issue-work-segment
                            (work (take 5 (cddr pins))))
                 s03-a-valid-layer-gain-cursor-selects-the-next-slot-in-the-same-lane
                 (:instance stories260k-fit03-two-released-layer-gain-intake-clocks-route-the-current-activation-and-trained-coefficient-to-issue
                            (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (car (take 5 (cddr pins)))))
                 (:instance s03-a-layer-gain-issue-reads-the-saved-instruction-number
                            (pins (car (take 5 (cddr pins)))) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-trained-work-edge
                                    (mv-nth 0 (s03-trained-work-edge prior (car pins))) (cadr pins)))))
                 (:instance s03-the-first-layer-gain-multiply-clock-drives-both-reference-operands
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-trained-work-edge
                                     (mv-nth 0 (s03-trained-work-edge prior (car pins))) (cadr pins)))
                                  (car (take 5 (cddr pins))) (s260-source-configuration)))
                            (x (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape))
                            (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                                                ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-a-complete-layer-wide-product-retires-the-correct-reference-word-to-the-physical-destination
                            (prior (mv-nth 0 (s03-trained-work-edge
                                     (mv-nth 0 (s03-trained-work-edge prior (car pins))) (cadr pins))))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))
                            (common (s260-source-configuration))
                            (x (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape))
                            (y (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                                             ram (acl2::stories260k-fixed-rom) tape)) (z 0))
                 (:instance s03-the-layer-gain-multiply-uses-the-same-model-value-as-the-reference-row
                            (x (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape))
                            (w (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                                             ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-a-released-fast-slot-without-an-x-destination-frames-the-physical-activation-bank
                            (age 0) (common (s260-source-configuration))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge
                                          member-equal (:e s03-layer-normalization-product-opcode) nth
                                          car-cons cdr-cons cons-equal (:e svar)
                                          (:e zp) (:e equal) (:e <) (:e natp) (:e bitp) (:e binary-+)
                                          (:e len) (:e unsigned-byte-p) (:e loghead))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
