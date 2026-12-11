(in-package "SV")
(include-book "source-final-normalization-gain-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-wide-product-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-five-final-gain-work-clocks-include-an-issue-pin
  (implies (equal (len work) 5) (consp work))
  :hints (("Goal" :cases ((consp work)) :in-theory (enable len)))))

(local (defthmd s03-the-gain-product-is-the-reference-multiply-of-the-two-observed-words
  (equal (acl2::tp-value :mul (list (list nil x) (list nil gain) (list nil 0)))
         (acl2::s14-m1-op :mul x gain 0))
  :hints (("Goal" :in-theory (enable acl2::tp-value acl2::s14-m1-op)))))

(defthm stories260k-fit03-eight-released-final-gain-clocks-retire-the-trained-product-to-the-physical-numerator-register
  (b* ((common (s260-source-configuration))
       (next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 94 0 lane 0 0 0 pos pos))
       (end (list 1 0 95 0 lane 0 0 0 pos pos))
       (gain (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape))
       (product (acl2::s14-m1-op :mul x gain 0)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (unsigned-byte-p 6 lane) (signed-byte-p 16 x)
                  (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))
      (and (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 product))
           (signed-byte-p 47 product)
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                            (common (s260-source-configuration)))
                 (:instance s03-five-final-gain-work-clocks-include-an-issue-pin (work (take 5 (cddr pins))))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins (take 5 (cddr pins))) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-trained-work-edge (mv-nth 0 (s03-trained-work-edge prior (car pins))) (cadr pins)))))
                 (:instance stories260k-fit03-the-released-gain-intake-supplies-the-physical-activation-and-trained-gain-to-the-multiplier
                            (fetch-pin (car pins)) (wait-pin (cadr pins))
                            (issue-pin (car (take 5 (cddr pins)))))
                 (:instance stories260k-fit03-each-complete-final-normalization-wide-product-retires-its-reference-word-to-the-physical-scalar
                            (pc 94) (pins (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))
                            (prior (mv-nth 0 (s03-trained-work-edge (mv-nth 0 (s03-trained-work-edge prior (car pins))) (cadr pins))))
                            (common (s260-source-configuration))
                            (y (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape)) (z 0))
                 (:instance s03-the-gain-product-is-the-reference-multiply-of-the-two-observed-words
                            (gain (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape)))
                 s03-the-trained-final-gains-fit-the-signed-fitted-port
                 (:instance acl2::s14-m1-gain-and-rotary-products-fit
                            (acl2::x x) (acl2::y 0) (acl2::cosine 0) (acl2::sine 0)
                            (acl2::gain (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape))))
           :in-theory (union-theories '(s03-trained-work-edge s03-final-normalization-cursor-successor
                                        (:e nth) (:e s03-final-normalization-opcode) (:e loghead)
                                        (:e signed-byte-p) (:e member-equal) (:e <) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
