; Exact ordinary scratch source and destination banks for the literal schedule.
(in-package "ACL2")

(include-book "reference-fitted-scratch-catalog" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun m5d-scratch-source-banks (args)
  (if (endp args) nil
    (let ((bank (and (consp (car args)) (caar args))))
      (if (m5d-scratch-type bank)
          (cons bank (m5d-scratch-source-banks (cdr args)))
        (m5d-scratch-source-banks (cdr args))))))

(defund m5d-scratch-template-footprint (pc ell pos)
  (let* ((ins (car (m5d-literal-site-decode pc 0 0 0 ell pos)))
         (dst (caadr ins)))
    (list (m5d-scratch-source-banks (cddr ins))
          (and (m5d-scratch-type dst) dst))))

(defun m5d-scratch-footprints-below (n)
  (if (zp n) nil
    (cons (m5d-scratch-template-footprint (1- n) 0 0)
          (m5d-scratch-footprints-below (1- n)))))

(defconst *m5d-scratch-site-footprints*
  (reverse (m5d-scratch-footprints-below 104)))

(local
 (defun m5d-scratch-footprint-pcs (n ell pos)
  (or (zp n)
      (and (equal (m5d-scratch-template-footprint (1- n) ell pos)
                  (nth (1- n) *m5d-scratch-site-footprints*))
           (m5d-scratch-footprint-pcs (1- n) ell pos)))))

(local
 (defun m5d-scratch-footprint-layers (n pos)
  (or (zp n)
      (and (m5d-scratch-footprint-pcs 104 (1- n) pos)
           (m5d-scratch-footprint-layers (1- n) pos)))))

(local
 (defun m5d-scratch-footprint-positions (n)
  (or (zp n)
      (and (m5d-scratch-footprint-layers 5 (1- n))
           (m5d-scratch-footprint-positions (1- n))))))

(assert-event (and (equal (len *m5d-scratch-site-footprints*) 104)
                   (m5d-scratch-footprint-positions 128)))

(local
 (defthmd m5d-scratch-footprint-at-position
  (implies (and (natp pos) (natp n) (< pos n) (m5d-scratch-footprint-positions n))
    (m5d-scratch-footprint-layers 5 pos))
  :hints (("Goal" :induct (m5d-scratch-footprint-positions n)
     :in-theory (disable m5d-scratch-footprint-layers)))))

(local
 (defthmd m5d-scratch-footprint-at-layer
  (implies (and (natp ell) (natp n) (< ell n) (m5d-scratch-footprint-layers n pos))
    (m5d-scratch-footprint-pcs 104 ell pos))
  :hints (("Goal" :induct (m5d-scratch-footprint-layers n pos)
     :in-theory (disable m5d-scratch-footprint-pcs)))))

(local
 (defthmd m5d-scratch-footprint-at-pc
  (implies (and (natp pc) (natp n) (< pc n) (m5d-scratch-footprint-pcs n ell pos))
    (equal (m5d-scratch-template-footprint pc ell pos)
           (nth pc *m5d-scratch-site-footprints*)))
  :hints (("Goal" :induct (m5d-scratch-footprint-pcs n ell pos)
     :in-theory (disable m5d-scratch-template-footprint nth)))))

(defthmd m5d-scratch-footprint-is-exact-at-every-legal-layer-position-and-pc
  (implies (and (natp pc) (< pc 104) (natp ell) (< ell 5) (natp pos) (< pos 128))
    (equal (m5d-scratch-template-footprint pc ell pos) (nth pc *m5d-scratch-site-footprints*)))
  :hints (("Goal"
    :use ((:instance m5d-scratch-footprint-at-position (n 128))
          (:instance m5d-scratch-footprint-at-layer (n 5))
          (:instance m5d-scratch-footprint-at-pc (n 104)))
    :in-theory (union-theories '((:e m5d-scratch-footprint-positions) (:e natp) (:e <) (:e equal))
                               (theory 'minimal-theory))
    :do-not-induct t)))
