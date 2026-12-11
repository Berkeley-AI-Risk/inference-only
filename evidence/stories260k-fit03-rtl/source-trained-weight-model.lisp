(in-package "SV")
(include-book "source-fit03-weight-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "projection-saturation/projection-saturation" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "native-rom/native-rom" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-trained-weight-coordinate-p (bank ell row col)
  (let ((shape (assoc-eq bank *s14-table-geometry*)))
    (and shape (natp ell) (< ell (cadr shape)) (natp row) (< row (caddr shape))
         (natp col) (< col (cadddr shape)))))

(local (defthmd s03-row-major-weight-coordinates-survive-packing-by-their-table-strides
  (b* ((stride (* rows cols)) (inner (+ (* row cols) col)) (flat (+ (* ell stride) inner)))
    (implies (and (posp layers) (posp rows) (posp cols) (natp ell) (< ell layers)
                  (natp row) (< row rows) (natp col) (< col cols))
      (and (natp flat) (< flat (* layers stride)) (equal (floor flat stride) ell)
           (equal (mod (floor flat cols) rows) row) (equal (mod flat cols) col))))
  :hints (("Goal"
           :use ((:instance acl2::s14-row-major-digits (acl2::j (+ (* row cols) col)) (acl2::r ell) (acl2::cols (* rows cols)))
                 (:instance acl2::s14-row-major-digits (acl2::j row) (acl2::r ell) (acl2::cols rows))
                 (:instance acl2::s14-row-major-digits (acl2::j col) (acl2::r (+ (* ell rows) row)) (acl2::cols cols)))
           :in-theory (disable floor mod)
           :nonlinearp t
           :do-not-induct t))))

(defthmd s03-a-trained-weight-coordinate-round-trips-through-its-physical-address
  (let* ((key (list :rom bank ell row col))
         (address (s14-flat-address key)))
    (implies (s03-trained-weight-coordinate-p bank ell row col)
      (and (natp address) (< address 260032)
           (equal (s260-address-from-pins :weights address) key))))
  :hints (("Goal"
           :cases ((eq bank :emb) (eq bank :an) (eq bank :wq) (eq bank :wk) (eq bank :wv) (eq bank :wo)
                   (eq bank :fn) (eq bank :w1) (eq bank :w2) (eq bank :w3) (eq bank :final))
           :use ((:instance s03-row-major-weight-coordinates-survive-packing-by-their-table-strides
                            (layers (cadr (assoc-eq bank *s14-table-geometry*)))
                            (rows (caddr (assoc-eq bank *s14-table-geometry*)))
                            (cols (cadddr (assoc-eq bank *s14-table-geometry*)))))
           :in-theory (e/d (s03-trained-weight-coordinate-p s14-flat-address s14-rom-offset
                            s260-address-from-pins s260-probe-weight-address)
                           (floor mod))
           :nonlinearp t
           :do-not-induct t)))

(local (defund s03-the-trained-coefficient-at-the-physical-weight-address (address)
  (acl2::tp-read (s260-address-from-pins :weights address) nil (acl2::stories260k-fixed-rom) nil)))

(local (defun s03-trained-weight-suffix-agrees-with-the-reference-p (words base)
  (if (endp words) t
    (and (equal (car words) (s03-the-trained-coefficient-at-the-physical-weight-address base))
         (s03-trained-weight-suffix-agrees-with-the-reference-p (cdr words) (1+ (nfix base)))))))

(local (defthmd s03-the-ground-fit03-weight-image-matches-all-260032-fixed-reference-coefficients
  (s03-trained-weight-suffix-agrees-with-the-reference-p (s260-trained-rom-words :weights) 0)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-trained-weight-suffix-agrees-with-the-reference-p)
                                        (:e s260-trained-rom-words))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-address-of-a-checked-weight-suffix-selects-the-reference-coefficient
  (implies (and (natp base) (natp offset) (< offset (len words))
                (s03-trained-weight-suffix-agrees-with-the-reference-p words base))
    (equal (nth offset words) (s03-the-trained-coefficient-at-the-physical-weight-address (+ base offset))))
  :hints (("Goal"
           :induct (list (nth offset words) (s03-trained-weight-suffix-agrees-with-the-reference-p words base))
           :in-theory (enable s03-trained-weight-suffix-agrees-with-the-reference-p)
           :do-not '(generalize fertilize)))))

(local (defthmd s03-a-trained-tensor-coefficient-depends-only-on-the-rom-and-coordinates
  (equal (acl2::tp-read (list :rom bank ell row col) nil rom nil)
         (acl2::tp-read (list :rom bank ell row col) ram rom tape))
  :hints (("Goal"
           :expand ((acl2::tp-read (list :rom bank ell row col) nil rom nil)
                    (acl2::tp-read (list :rom bank ell row col) ram rom tape))
           :in-theory (union-theories '(car-cons (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-every-trained-weight-coordinate-agrees-with-the-signed-reference-coefficient
  (b* ((key (list :rom bank ell row col))
       (address (s14-flat-address key))
       (value (acl2::tp-read key ram (acl2::stories260k-fixed-rom) tape)))
    (implies (s03-trained-weight-coordinate-p bank ell row col)
      (and (natp address) (< address 260032) (signed-byte-p 10 value)
           (equal (nth address (s260-trained-rom-words :weights)) value))))
  :hints (("Goal"
           :use (s03-a-trained-weight-coordinate-round-trips-through-its-physical-address
                 s03-the-ground-fit03-weight-image-matches-all-260032-fixed-reference-coefficients
                 s260-logical-rom-order-checked
                 (:instance s03-a-trained-tensor-coefficient-depends-only-on-the-rom-and-coordinates
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-each-address-of-a-checked-weight-suffix-selects-the-reference-coefficient
                            (base 0) (offset (s14-flat-address (list :rom bank ell row col)))
                            (words (s260-trained-rom-words :weights)))
                 (:instance s260-weight-image-at-logical-address (a (s14-flat-address (list :rom bank ell row col)))))
           :in-theory (union-theories '(s03-the-trained-coefficient-at-the-physical-weight-address
                                        natp (:e nth) car-cons cdr-cons (:e equal) (:e zp) (:e binary-+)
                                        acl2::unicity-of-0 acl2::fix)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
