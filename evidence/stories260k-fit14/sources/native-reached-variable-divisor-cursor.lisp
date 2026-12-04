(in-package "SV")
(include-book "native-reached-variable-divisor-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-refinement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defund s14-reached-divider-decoder-dimensions-p (pos)
  (let ((attention (s14-progress-decode 52 pos))
        (swiglu (s14-progress-decode 82 pos)))
    (and (equal (nth 3 attention) 64) (equal (nth 3 swiglu) 172)
         (equal (nth 4 swiglu) 1) (equal (nth 5 swiglu) 1)))))

(local (defun s14-reached-divider-check-positions (n)
  (if (zp n) t
    (and (s14-reached-divider-decoder-dimensions-p (1- n))
         (s14-reached-divider-check-positions (1- n))))))

(local (defthmd s14-reached-divider-dimension-check-covers-each-position
  (implies (and (natp pos) (natp n) (< pos n) (s14-reached-divider-check-positions n))
    (s14-reached-divider-decoder-dimensions-p pos))
  :hints (("Goal" :induct (s14-reached-divider-check-positions n)
    :in-theory (enable s14-reached-divider-check-positions)))))

(local (defthmd s14-reached-divider-decoder-has-the-original-source-dimensions
  (implies (and (natp pos) (< pos 128))
    (s14-reached-divider-decoder-dimensions-p pos))
  :hints (("Goal"
    :use ((:instance s14-reached-divider-dimension-check-covers-each-position (n 128)))
    :in-theory (union-theories '((:e natp) (:e s14-reached-divider-check-positions))
      (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-reached-live-divider-cursor-selects-a-positive-original-denominator
  (let* ((ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
         (read (acl2::tp-args (cddr (nth pc *s14-pc-insns*))
                              (s14-entry-locals i j k ell pos) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (member-equal pc '(8 52 65 82 96))
                  (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
      (posp (cadadr read))))
  :hints (("Goal" :cases ((equal pc 52) (equal pc 82) (equal pc 96))
    :use (s14-reached-divider-decoder-has-the-original-source-dimensions
          s14-reached-reference-ranges-supply-positive-denominators-at-the-five-variable-sites)
    :in-theory (union-theories '(s14-progress-domain s14-reached-divider-decoder-dimensions-p
        unsigned-byte-p integer-range-p natp nth (:e zp) (:e equal) (:e expt)
        (:e binary-+) (:e <) member-equal car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-live-variable-divider-cursor-supplies-the-source-width
  (let* ((ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
         (read (acl2::tp-args (cddr (nth pc *s14-pc-insns*))
                              (s14-entry-locals i j k ell pos) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (member-equal pc '(8 52 65 82 96))
                  (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
      (and (posp (cadadr read))
           (unsigned-byte-p 64 (cadadr read))
           (unsigned-byte-p (cond ((equal pc 52) 39) ((equal pc 82) 40) (t 23))
                            (cadadr read)))))
  :hints (("Goal" :cases ((equal pc 52) (equal pc 82) (equal pc 96))
    :use (s14-reached-divider-decoder-has-the-original-source-dimensions
          s14-reached-reference-variable-divisors-fit-the-fitted-request-word)
    :in-theory (union-theories '(s14-progress-domain s14-reached-divider-decoder-dimensions-p
        unsigned-byte-p integer-range-p natp nth (:e zp) (:e equal) (:e expt)
        (:e binary-+) (:e <) member-equal car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
