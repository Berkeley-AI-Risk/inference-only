; A checked inventory of all fitted instructions with a scalar port. The
; finite audit covers the symbolic program's legal layer and position grid.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defconst *m5d-scalar-instruction-sites*
  '(0 1 2 3 4 5 6 7 8 9 12 13 16 17 20 21
    22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37
    44 45 47 48 55 56 57 58 59 60 61 62 63 64 65 66
    69 70 73 74 75 76 77 78 79 80 81 82 83
    86 87 88 89 90 91 92 93 94 95 96 97 100 101 102 103))

(local
 (defun m5d-literal-scalar-address-p (addr)
   (and (consp addr) (not (consp (cdr addr))) (if (m5d-original-scalar-width (car addr)) t nil))))

(local
 (defun m5d-literal-scalar-ports-p (ports)
   (and (consp ports)
        (or (m5d-literal-scalar-address-p (car ports))
            (m5d-literal-scalar-ports-p (cdr ports))))))

(local
 (defun m5d-scalar-footprint-law (pc ell pos)
   (equal (m5d-literal-scalar-ports-p (cdar (m5d-literal-site-decode pc 0 0 0 ell pos)))
          (if (member-equal pc *m5d-scalar-instruction-sites*) t nil))))

(local
 (defun m5d-scalar-footprint-pcs (n ell pos)
   (or (zp n)
       (and (m5d-scalar-footprint-law (1- n) ell pos)
            (m5d-scalar-footprint-pcs (1- n) ell pos)))))

(local
 (defun m5d-scalar-footprint-layers (n pos)
   (or (zp n)
       (and (m5d-scalar-footprint-pcs 104 (1- n) pos)
            (m5d-scalar-footprint-layers (1- n) pos)))))

(local
 (defun m5d-scalar-footprint-positions (n)
   (or (zp n)
       (and (m5d-scalar-footprint-layers 5 (1- n))
            (m5d-scalar-footprint-positions (1- n))))))

(local (assert-event (and (equal (len *m5d-scalar-instruction-sites*) 77)
                          (m5d-scalar-footprint-positions 128))))

(local
 (defthmd m5d-scalar-footprint-at-position
   (implies (and (natp pos) (natp n) (< pos n) (m5d-scalar-footprint-positions n))
     (m5d-scalar-footprint-layers 5 pos))
   :hints (("Goal" :induct (m5d-scalar-footprint-positions n)
            :in-theory (disable m5d-scalar-footprint-layers)))))

(local
 (defthmd m5d-scalar-footprint-at-layer
   (implies (and (natp ell) (natp n) (< ell n) (m5d-scalar-footprint-layers n pos))
     (m5d-scalar-footprint-pcs 104 ell pos))
   :hints (("Goal" :induct (m5d-scalar-footprint-layers n pos)
            :in-theory (disable m5d-scalar-footprint-pcs)))))

(local
 (defthmd m5d-scalar-footprint-at-pc
   (implies (and (natp pc) (natp n) (< pc n) (m5d-scalar-footprint-pcs n ell pos))
     (m5d-scalar-footprint-law pc ell pos))
   :hints (("Goal" :induct (m5d-scalar-footprint-pcs n ell pos)
            :in-theory (disable m5d-scalar-footprint-law)))))

(local
 (defthmd m5d-every-live-coordinate-has-the-checked-scalar-footprint
  (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
    (equal (m5d-literal-scalar-ports-p (cdar (m5d-literal-site-decode pc i j k ell pos)))
           (if (member-equal pc *m5d-scalar-instruction-sites*) t nil)))
  :hints (("Goal"
    :use ((:instance m5d-scalar-footprint-at-position (n 128))
          (:instance m5d-scalar-footprint-at-layer (n 5))
          (:instance m5d-scalar-footprint-at-pc (n 104)))
    :in-theory (union-theories '(m5d-scalar-footprint-law m5d-literal-site-decode
       m5d-live-coordinate-p m5d-hardware-coordinate-p car-cons cdr-cons
       (:e m5d-scalar-footprint-positions) (:e natp) (:e <) (:e equal))
      (theory 'minimal-theory))
    :do-not-induct t))))

(local
 (defthmd m5d-nonscalar-template-address-cannot-select-a-scalar-cell
  (implies (not (m5d-literal-scalar-address-p addr))
    (m5d-original-scalar-value-fits (tp-address addr env) value))
  :hints (("Goal"
    :cases ((consp (cdr addr)))
    :expand ((tp-indices (cdr addr) env))
    :in-theory (e/d (m5d-original-scalar-value-fits m5d-original-scalar-width tp-address)
                    (tp-indices signed-byte-p))
    :do-not-induct t))))

(local
 (defthmd m5d-nonscalar-template-operands-cannot-select-scalar-arguments
  (implies (not (m5d-literal-scalar-ports-p args))
    (m5d-original-scalar-arguments-fit (tp-args args env ram rom tape)))
  :hints (("Goal" :induct (tp-args args env ram rom tape)
    :in-theory (e/d (tp-args m5d-nonscalar-template-address-cannot-select-a-scalar-cell)
                    (tp-read tp-address tp-index m5d-literal-scalar-address-p)))
    ("Subgoal *1/2" :use ((:instance m5d-nonscalar-template-address-cannot-select-a-scalar-cell
                            (addr (car args)) (value (tp-read (tp-address (car args) env) ram rom tape))))
      :in-theory (enable m5d-original-scalar-value-fits)))))

(local
 (defthmd m5d-adding-an-indexed-rom-source-does-not-affect-scalar-arguments
  (implies (consp (cdr addr))
    (equal (m5d-original-scalar-arguments-fit (append args (list (list addr v))))
           (m5d-original-scalar-arguments-fit args)))
  :hints (("Goal" :induct (m5d-original-scalar-arguments-fit args)
    :in-theory (enable m5d-original-scalar-value-fits)))))

(local
 (defthmd m5d-nonscalar-literal-transaction-vacuously-fits-scalar-lanes
  (implies (not (m5d-literal-scalar-ports-p (cdar decoded)))
    (m5d-original-scalar-transaction-fits (tp-transaction decoded ram rom tape)))
  :hints (("Goal"
    :use ((:instance m5d-nonscalar-template-address-cannot-select-a-scalar-cell
            (addr (cadar decoded)) (env (cadr decoded))
            (value (nth 3 (tp-transaction decoded ram rom tape))))
          (:instance m5d-nonscalar-template-operands-cannot-select-scalar-arguments
            (args (cddar decoded)) (env (cadr decoded))))
    :in-theory (e/d (m5d-original-scalar-transaction-fits tp-transaction
                     m5d-adding-an-indexed-rom-source-does-not-affect-scalar-arguments)
                    (tp-read tp-address tp-index tp-args tp-value))
    :do-not-induct t))))

(defthmd m5d-nonscalar-fitted-instructions-satisfy-the-scalar-contract
  (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                (not (member-equal pc *m5d-scalar-instruction-sites*)))
    (m5d-original-scalar-transaction-fits (m5d-fitted-prefix-transaction pc i j k ell pos rom tape)))
  :hints (("Goal"
    :use (m5d-every-live-coordinate-has-the-checked-scalar-footprint
          m5d-live-prefix-transaction-is-the-literal-site-transaction
          (:instance m5d-nonscalar-literal-transaction-vacuously-fits-scalar-lanes
            (decoded (m5d-literal-site-decode pc i j k ell pos))
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape))))
    :in-theory (union-theories '((:e if) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
