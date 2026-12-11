(in-package "SV")
(include-book "source-layer-normalization-square-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-activation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-square-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-five-clocks-in-a-square-work-segment-include-the-issue-pin
  (implies (equal (len work) 5) (consp work))
  :hints (("Goal" :cases ((consp work)) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-the-exact-square-instruction-domain-has-the-mac-opcode
  (implies (and (member-equal pc '(3 60))
                (s14-progress-domain (list 1 0 pc 0 lane 0 0 ell pos limit)))
    (equal (car (s14-progress-decode pc pos)) 6))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 lane 0 0 ell pos limit)))
                 s03-layer-normalization-products-decode-as-wide-multiply-and-accumulate)
           :in-theory (union-theories '(member-equal (:e s03-layer-normalization-product-opcode)
                                        len true-listp nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-layer-square-clocks-accumulate-the-actual-activation-and-preserve-the-bank
  (b* ((entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91)))
       (next (s03-service-state-after-pins pins prior common))
       (updated (acl2::s14-m1-op :mac sum x x)))
    (implies (and (member-equal pc '(3 60)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (signed-byte-p 16 x) (acl2::s14-integer-between sum 0 (* lane 1073741824))
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum)
                  (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))
      (and (equal (nth 0 (s03-normalization-scalars t next)) updated)
           (acl2::s14-integer-between updated 0 (* (1+ lane) 1073741824))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use (s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                 s03-the-exact-square-instruction-domain-has-the-mac-opcode
                 (:instance s03-the-five-clocks-in-a-square-work-segment-include-the-issue-pin (work (take 5 (cddr pins))))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins (take 5 (cddr pins)))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                      (cadr pins) common)))))
                 (:instance acl2::stories260k-fit03-each-of-the-64-reference-square-steps-fits-the-physical-accumulator-with-no-truncation
                            (acl2::lane lane) (acl2::sum sum) (acl2::x x))
                 (:instance acl2::s03-a-reference-square-row-adds-the-signed-square-to-the-current-sum (acl2::sum sum) (acl2::x x))
                 (:instance stories260k-fit03-two-layer-square-intake-clocks-bring-the-actual-sum-and-signed-activation-to-the-issued-mac
                            (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (car (take 5 (cddr pins)))))
                 (:instance stories260k-fit03-a-complete-layer-wide-product-retires-the-correct-reference-word-to-the-physical-destination
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                      (cadr pins) common))))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))
                            (x sum) (y x) (z x))
                 (:instance stories260k-fit03-a-released-fast-slot-without-an-x-destination-frames-the-physical-activation-bank
                            (age 0)))
           :in-theory (set-difference-theories
                        (union-theories '(acl2::s14-integer-between signed-byte-p integer-range-p member-equal
                                          (:e s03-layer-normalization-product-opcode) nth car-cons cdr-cons
                                          (:e zp) (:e equal) (:e <) (:e natp) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
