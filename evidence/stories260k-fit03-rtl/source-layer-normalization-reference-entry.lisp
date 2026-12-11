(in-package "SV")
(include-book "source-layer-normalization-gain-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "root-math/root-math" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-matching-layer-activation-suffix-is-a-sixteen-bit-reference-sequence
  (implies (and (natp i) (natp n) (<= (+ i n) 64)
                (s03-final-normalization-activation-bank-matches-p saved ram rom tape))
    (acl2::s14-a16-listp (acl2::s14-rms-input-sequence i n ram rom tape)))
  :hints (("Goal"
           :induct (acl2::s14-rms-input-sequence i n ram rom tape)
           :in-theory (e/d (acl2::s14-rms-input-sequence acl2::s14-a16-listp)
                           (acl2::tp-read s03-final-normalization-activation-bank-matches-p)))
          ("Subgoal *1/2"
           :use ((:instance s03-final-normalization-activation-bank-matches-p-necc (lane i)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (acl2::tp-read s03-final-normalization-activation-bank-matches-p))))))

(local (defthmd s03-the-fit03-reference-layer-root-fits-the-signed-divider-lane
  (implies (and (posp rad) (unsigned-byte-p 45 rad))
    (signed-byte-p 48 (acl2::s14-m1-op :isqrt rad 0 0)))
  :hints (("Goal"
           :use ((:instance acl2::ssv-isqrt-is-the-floor-square-root (acl2::n rad))
                 (:instance s14-pilot-root-scan-is-the-reference-scan
                            (n rad) (bits (integer-length rad)) (acc 0))
                 (:instance acl2::s14-m1-isqrt-produces-a-positive-integer (acl2::rad rad)))
           :in-theory (e/d (acl2::s14-m1-op acl2::tp-value acl2::ssv-isqrt
                            posp unsigned-byte-p signed-byte-p integer-range-p)
                           (acl2::tp-root-iter acl2::ssv-isqrt-bits integer-length))
           :nonlinearp t
           :do-not-induct t))))

(defthmd s03-the-reference-layer-rms-setup-computes-a-positive-signed-denominator-and-preserves-each-input
  (b* ((gain-ram (acl2::tp-run-plan (take 3 (acl2::tp-rms gain :x 64 ell pos)) ram rom tape))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape)))
    (implies (s03-final-normalization-activation-bank-matches-p saved ram rom tape)
      (and (posp den) (signed-byte-p 48 den)
           (equal (acl2::tp-read '(:den) gain-ram rom tape) den)
           (equal (acl2::tp-read (list :x lane) gain-ram rom tape)
                  (acl2::tp-read (list :x lane) ram rom tape)))))
  :hints (("Goal"
           :use ((:instance s03-a-matching-layer-activation-suffix-is-a-sixteen-bit-reference-sequence (i 0) (n 64))
                 (:instance acl2::s14-m1-rms-64-products-and-radicand-fit
                            (acl2::xs (acl2::s14-rms-input-sequence 0 64 ram rom tape)))
                 (:instance acl2::s14-rms-den-read-from-arbitrary-initial-scratch
                            (acl2::gain gain) (acl2::ell ell) (acl2::pos pos)
                            (acl2::ram ram) (acl2::rom rom) (acl2::tape tape))
                 (:instance acl2::s14-real-first-three-rms-blocks-preserve-every-source-coordinate
                            (acl2::gain gain) (acl2::ell ell) (acl2::pos pos)
                            (acl2::ram ram) (acl2::rom rom) (acl2::tape tape) (acl2::q lane))
                 (:instance s03-the-fit03-reference-layer-root-fits-the-signed-divider-lane
                            (rad (acl2::s14-m1-op :mac 10737
                                  (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256))))
           :in-theory (union-theories '(acl2::s03-final-normalization-reference-denominator
                                        acl2::s14-rms-sequence-length (:e natp) (:e <) (:e nfix) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-agreement-with-reference-layer-activations-survives-the-reference-rms-setup
  (b* ((gain-ram (acl2::tp-run-plan (take 3 (acl2::tp-rms gain :x 64 ell pos)) ram rom tape)))
    (implies (s03-final-normalization-activation-bank-matches-p saved ram rom tape)
      (s03-final-normalization-activation-bank-matches-p saved gain-ram rom tape)))
  :hints (("Goal"
           :expand ((s03-final-normalization-activation-bank-matches-p
                     saved (acl2::tp-run-plan (take 3 (acl2::tp-rms gain :x 64 ell pos)) ram rom tape) rom tape))
           :use ((:instance s03-final-normalization-activation-bank-matches-p-necc
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                   saved (acl2::tp-run-plan (take 3 (acl2::tp-rms gain :x 64 ell pos)) ram rom tape) rom tape)))
                 (:instance s03-the-reference-layer-rms-setup-computes-a-positive-signed-denominator-and-preserves-each-input
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                   saved (acl2::tp-run-plan (take 3 (acl2::tp-rms gain :x 64 ell pos)) ram rom tape) rom tape))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(defthmd s03-agreement-after-the-reference-rms-setup-still-uses-the-original-reference-activations
  (b* ((gain-ram (acl2::tp-run-plan (take 3 (acl2::tp-rms gain :x 64 ell pos)) ram rom tape)))
    (implies (s03-final-normalization-activation-bank-matches-p saved gain-ram rom tape)
      (s03-final-normalization-activation-bank-matches-p saved ram rom tape)))
  :hints (("Goal"
           :expand ((s03-final-normalization-activation-bank-matches-p saved ram rom tape))
           :use ((:instance s03-final-normalization-activation-bank-matches-p-necc
                            (ram (acl2::tp-run-plan (take 3 (acl2::tp-rms gain :x 64 ell pos)) ram rom tape))
                            (lane (s03-final-normalization-activation-bank-matches-p-witness saved ram rom tape)))
                 (:instance acl2::s14-real-first-three-rms-blocks-preserve-every-source-coordinate
                            (acl2::gain gain) (acl2::ell ell) (acl2::pos pos)
                            (acl2::ram ram) (acl2::rom rom) (acl2::tape tape)
                            (acl2::q (s03-final-normalization-activation-bank-matches-p-witness saved ram rom tape))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
