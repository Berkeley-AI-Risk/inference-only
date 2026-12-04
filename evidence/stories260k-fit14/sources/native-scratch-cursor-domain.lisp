(in-package "SV")
(include-book "cursor-progress" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "snapshot-scratch-m1" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defund s14-scratch-decoder-row-agrees (pc pos)
   (equal (s14-progress-decode pc pos)
          (svexlist-eval (nth pc *s14-hardware-table*) (list (cons "pos" pos))))))

(local
 (defun s14-scratch-decoder-sites-agree (count pos)
   (or (zp count)
       (and (s14-scratch-decoder-row-agrees (1- count) pos)
            (s14-scratch-decoder-sites-agree (1- count) pos)))))

(local
 (defun s14-scratch-decoder-positions-agree (count)
   (or (zp count)
       (and (s14-scratch-decoder-sites-agree 104 (1- count))
            (s14-scratch-decoder-positions-agree (1- count))))))

(local (assert-event (s14-scratch-decoder-positions-agree 128)))

(local
 (defthmd s14-scratch-checked-positions-cover-a-valid-position
   (implies (and (natp pos) (natp count) (< pos count)
                 (s14-scratch-decoder-positions-agree count))
     (s14-scratch-decoder-sites-agree 104 pos))
   :hints (("Goal" :induct (s14-scratch-decoder-positions-agree count)
                    :in-theory (enable s14-scratch-decoder-positions-agree)))))

(local
 (defthmd s14-scratch-checked-sites-cover-a-valid-pc
   (implies (and (natp pc) (natp count) (< pc count)
                 (s14-scratch-decoder-sites-agree count pos))
     (s14-scratch-decoder-row-agrees pc pos))
   :hints (("Goal" :induct (s14-scratch-decoder-sites-agree count pos)
                    :in-theory (enable s14-scratch-decoder-sites-agree)))))

(defthmd s14-scratch-port-table-and-actual-progress-decoder-agree-at-every-valid-site
  (implies (and (natp pc) (< pc 104) (natp pos) (< pos 128))
    (equal (svexlist-eval (nth pc *s14-hardware-table*) (list (cons "pos" pos)))
           (s14-progress-decode pc pos)))
  :hints (("Goal"
    :use ((:instance s14-scratch-checked-positions-cover-a-valid-position (count 128))
          (:instance s14-scratch-checked-sites-cover-a-valid-pc (count 104)))
    :in-theory (union-theories '(s14-scratch-decoder-row-agrees
           (:e s14-scratch-decoder-positions-agree) (:e natp) (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fitted-progress-domain-supplies-the-ordinary-scratch-address-domain
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (s14-scratch-operating-domain (list pc i j k ell pos)))
  :hints (("Goal"
    :use (s14-scratch-port-table-and-actual-progress-decoder-agree-at-every-valid-site)
    :in-theory (union-theories '(s14-progress-domain s14-scratch-operating-domain
          s14-in-address-domain unsigned-byte-p integer-range-p natp
          nth (:e nth) (:e zp) (:e binary-+) (:e expt) (:e <) (:e integerp)
          (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
