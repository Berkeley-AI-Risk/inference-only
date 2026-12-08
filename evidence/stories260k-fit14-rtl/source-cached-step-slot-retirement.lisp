(in-package "SV")

(include-book "source-cached-step-tape-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cached-step-iterative" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cached-step-rom-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cached-step-exponential" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cached-step-embedding" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; Check instruction classes and slot lengths against the exact program.

(defund s260-cached-step-site-covered-p (pc)
  (b* ((op (car (s260-address-instruction pc))))
    (if (member-eq op '(:div :isqrt))
        (equal (acl2::tp-slot op) 128)
      (and (equal (acl2::tp-slot op) 8)
           (or (< 0 (s260-fast-register-arity op))
               (equal pc 1)
               (s260-local-product-site-p pc)
               (s260-explicit-trained-weight-site-p pc)
               (s260-rotary-product-site-p pc)
               (member-equal pc '(43 51 48 76)))))))

(defun s260-cached-step-program-covered-p (n)
  (if (zp n) t
    (and (s260-cached-step-site-covered-p (1- n))
         (s260-cached-step-program-covered-p (1- n)))))

(defthmd s260-checked-cached-step-program-covers-a-site
  (implies (and (s260-cached-step-program-covered-p n) (natp pc) (< pc (nfix n)))
           (s260-cached-step-site-covered-p pc))
  :hints (("Goal" :induct (s260-cached-step-program-covered-p n)
           :in-theory (disable s260-cached-step-site-covered-p))))

(defthmd s260-the-cached-step-retirement-proofs-cover-all-104-sites
  (implies (and (natp pc) (< pc 104)) (s260-cached-step-site-covered-p pc))
  :hints (("Goal" :use ((:instance s260-checked-cached-step-program-covers-a-site (n 104)))
           :in-theory (union-theories '((:e s260-cached-step-program-covered-p) (:e nfix))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-covered-slot-cases-apply-to-the-aligned-transaction
  (b* ((q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (op (car (acl2::m5d-inflight rom s))))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (if (member-eq op '(:div :isqrt))
                 (equal (acl2::tp-slot op) 128)
               (and (equal (acl2::tp-slot op) 8)
                    (or (< 0 (s260-fast-register-arity op))
                        (equal pc 1)
                        (s260-local-product-site-p pc)
                        (s260-explicit-trained-weight-site-p pc)
                        (s260-rotary-product-site-p pc)
                        (member-equal pc '(43 51 48 76)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-aligned-transaction-has-the-current-source-operation
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-the-cached-step-retirement-proofs-cover-all-104-sites
                   (pc (nth 2 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-cached-step-site-covered-p eq
                                        member-equal (:e member-equal) (:e equal))
                                      (theory 'minimal-theory)))))

; Combine the site proofs at a matched instruction boundary.

(defthmd s260-an-eight-clock-slot-preserves-both-idle-units
  (b* ((tx (acl2::m5d-inflight rom s))
       (after (s260-state-after-pins slot prior fixed)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 0)
                  (equal (acl2::tp-slot (car tx)) 8)
                  (not (member-eq (car tx) '(:div :isqrt)))
                  (acl2::tp-pins-p slot) (<= (len slot) 8)
                  (s260-compute-segment-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom s)
                  (s260-typed-idle-unit :root (s260-saved-engine :root prior fixed))
                  (s260-typed-idle-unit :divider (s260-saved-engine :divider prior fixed)))
             (and (s260-typed-idle-unit :root (s260-saved-engine :root after fixed))
                  (s260-typed-idle-unit :divider (s260-saved-engine :divider after fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit
                   (engine :root) (age 0) (pins slot) (tx (acl2::m5d-inflight rom s)))
                 (:instance s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit
                   (engine :divider) (age 0) (pins slot) (tx (acl2::m5d-inflight rom s))))
           :in-theory (union-theories '(s260-slot-control-position s260-engine-operation
                                        s260-offset-zero-at-any-slot-length eq member-equal
                                        (:e natp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-instruction-prefix-executes-and-retires-correctly
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom model))
       (size (acl2::tp-slot (car tx)))
       (start (nfix (acl2::tp-get :cached s)))
       (after (s260-state-after-pins slot prior fixed))
       (next-model (s260-reference-after-pins slot edge rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (acl2::tp-pins-p history)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (implies (equal pc 0) (s260-known-tape-word-p (nth 8 q) initial s))
                  (implies (or (equal pc 43) (equal pc 51))
                           (and (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                                (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                                (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                                (s260-cached-prefix-agrees-p initial s)))
                  (implies (or (equal pc 48) (equal pc 76))
                           (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise prior '(1 1) fixed))))
                  (s260-typed-idle-unit :root (s260-saved-engine :root prior fixed))
                  (s260-typed-idle-unit :divider (s260-saved-engine :divider prior fixed))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model)
                  (<= (len slot) size))
             (and (s260-matching-running-prefix-p slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx after fixed rom next-model)
                  (implies (equal (len slot) size)
                           (and (s260-typed-idle-unit :root (s260-saved-engine :root after fixed))
                                (s260-typed-idle-unit :divider (s260-saved-engine :divider after fixed)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-covered-slot-cases-apply-to-the-aligned-transaction
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                 stories260k-rtl-every-cached-ordinary-alu-slot-retires-the-reference-word
                 stories260k-rtl-every-cached-embedding-slot-retires-the-trained-coefficient
                 stories260k-rtl-the-thirteen-cached-products-with-local-operands-retire-correctly
                 stories260k-rtl-all-eleven-cached-trained-weight-products-retire-the-reference-word
                 stories260k-rtl-all-eight-cached-rotary-products-retire-the-reference-word
                 stories260k-rtl-both-cached-attention-products-retire-their-reference-results
                 stories260k-rtl-both-cached-exponential-lookups-retire-the-reference-word
                 (:instance stories260k-rtl-a-cached-iterative-slot-restores-both-idle-units-at-retirement
                   (fixed (s260-source-configuration)))
                 (:instance s260-an-eight-clock-slot-preserves-both-idle-units
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (edge (+ origin (len prefix)))))
           :in-theory (union-theories '(s260-matching-running-prefix-p eq member-equal
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
