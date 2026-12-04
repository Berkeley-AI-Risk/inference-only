(in-package "SV")
(include-book "routed-original-selected-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-rms-divisor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-attention-divisor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-swiglu-divisor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "root-domain" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/floor-mod/floor-mod" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (in-theory (disable acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom))))

(local (defthmd s14-reached-variable-divisor-reads-the-selected-scratch-address
  (implies (and (member-equal pc '(8 52 65 82 96)) (natp i))
    (equal (cadadr (acl2::tp-args (cddr (nth pc *s14-pc-insns*))
                                  (s14-entry-locals i j k ell pos) ram rom tape))
           (acl2::tp-read (cond ((equal pc 52) (list :sum (floor i 8)))
                                ((equal pc 82) '(:a))
                                (t '(:den))) ram rom tape)))
  :hints (("Goal"
    :in-theory (e/d (member-equal acl2::tp-args acl2::tp-address acl2::tp-indices
                     acl2::tp-index s14-entry-locals acl2::tp-get)
                    (acl2::tp-read floor (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))

(local (defthmd s14-reached-head-index-is-in-range
  (implies (and (natp i) (< i 64))
    (and (natp (floor i 8)) (< (floor i 8) 8)))
  :hints (("Goal" :in-theory (disable floor)))))

(defthmd s14-reached-reference-ranges-supply-positive-denominators-at-the-five-variable-sites
  (let* ((ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
         (rom (acl2::stories260k-fixed-rom))
         (read (acl2::tp-args (cddr (nth pc *s14-pc-insns*))
                              (s14-entry-locals i j k ell pos) ram rom tape)))
    (implies (and (member-equal pc '(8 52 65 82 96)) (natp i) (natp pos) (< pos 128)
                  (natp ell) (< ell 5) (implies (equal pc 96) (equal ell 0))
                  (implies (equal pc 52) (< i 64))
                  (implies (equal pc 82) (and (< i 172) (equal j 0) (equal k 0))))
      (posp (cadadr read))))
  :hints (("Goal" :cases ((equal pc 52) (equal pc 82))
    :use (s14-reached-head-index-is-in-range
          (:instance s14-reached-variable-divisor-reads-the-selected-scratch-address
                     (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
                     (rom (acl2::stories260k-fixed-rom)))
          (:instance acl2::m5d-original-reached-rms-divider-gets-a-strictly-positive-denominator
                     (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::tape tape)
                     (acl2::index (acl2::m5d-pc-index pc ell pos i j k)))
          (:instance acl2::m5d-original-reached-attention-divider-gets-a-strictly-positive-denominator
                     (acl2::ell ell) (acl2::pos pos) (acl2::h (floor i 8)) (acl2::tape tape)
                     (acl2::index (acl2::m5d-pc-index pc ell pos i j k)))
          (:instance acl2::m5d-original-reached-swiglu-divider-gets-a-strictly-positive-denominator
                     (acl2::ell ell) (acl2::pos pos) (acl2::i i) (acl2::tape tape)))
    :in-theory (union-theories '(s14-reached-operand-coordinate-ram member-equal (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-variable-divider-ranges-fit-the-request-word
   (and (implies (and (posp d) (signed-byte-p 40 d))
                 (and (unsigned-byte-p 39 d) (unsigned-byte-p 64 d)))
        (implies (and (posp d) (signed-byte-p 41 d))
                 (and (unsigned-byte-p 40 d) (unsigned-byte-p 64 d)))
        (implies (unsigned-byte-p 23 d) (unsigned-byte-p 64 d)))
   :hints (("Goal" :in-theory (enable posp unsigned-byte-p signed-byte-p integer-range-p)
                   :do-not-induct t))))

(defthmd s14-reached-reference-variable-divisors-fit-the-fitted-request-word
  (let* ((ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
         (rom (acl2::stories260k-fixed-rom))
         (args (acl2::tp-args (cddr (nth pc *s14-pc-insns*))
                             (s14-entry-locals i j k ell pos) ram rom tape))
         (d (cadadr args)))
    (implies (and (member-equal pc '(8 52 65 82 96)) (natp i)
                  (natp pos) (< pos 128) (natp ell) (< ell 5)
                  (implies (equal pc 96) (equal ell 0))
                  (implies (equal pc 52) (< i 64))
                  (implies (equal pc 82) (and (< i 172) (equal j 0) (equal k 0))))
      (and (posp d)
           (unsigned-byte-p 64 d)
           (unsigned-byte-p (cond ((equal pc 52) 39) ((equal pc 82) 40) (t 23)) d))))
  :hints (("Goal"
    :cases ((equal pc 52) (equal pc 82))
    :use (s14-reached-head-index-is-in-range
          s14-reached-reference-ranges-supply-positive-denominators-at-the-five-variable-sites
          (:instance s14-reached-variable-divisor-reads-the-selected-scratch-address
            (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
            (rom (acl2::stories260k-fixed-rom)))
          (:instance acl2::m5d-original-reached-attention-divider-gets-a-strictly-positive-denominator
            (acl2::ell ell) (acl2::pos pos) (acl2::h (floor i 8)) (acl2::tape tape)
            (acl2::index (acl2::m5d-pc-index pc ell pos i j k)))
          (:instance acl2::m5d-original-reached-swiglu-divider-gets-a-strictly-positive-denominator
            (acl2::ell ell) (acl2::pos pos) (acl2::i i) (acl2::tape tape))
          (:instance acl2::m5d-original-rms-divider-denominator-is-the-trained-root
            (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::tape tape)
            (acl2::index (acl2::m5d-pc-index pc ell pos i j k)))
          (:instance s14-positive-radicand-has-positive-23-bit-m1-root
            (rad (acl2::s14-m1-op :mac 10737
                   (acl2::s14-rms-scan
                     (acl2::s14-rms-input-sequence 0 64
                       (acl2::s14-reached-rms-entry (acl2::m5d-site-rms-gain pc) ell pos tape)
                       (acl2::stories260k-fixed-rom) tape) 0) 256))))
    :in-theory (union-theories '(s14-reached-operand-coordinate-ram member-equal
         s14-variable-divider-ranges-fit-the-request-word (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
