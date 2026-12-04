; From reset, every selected original ordinary scratch operand has its exact width.
(in-package "ACL2")

(include-book "reference-fitted-scratch-writes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scratch-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/butlast" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-get tp-reset (:e tp-reset) tp-read tp-write tp-transaction tp-decode tp-plan tp-count
  tp-run-plan tp-run-block m5d-reference-cache-shadows-through m5d-live-coordinate-p
  m5d-computational-prefix-at-site m5d-fitted-prefix-transaction m5d-scratch-type
  m5d-scratch-value-fits m5d-scratch-write-fits m5d-fresh-block-prefix-ram
  m5d-inflight s14-reference-span (tau-system))))

(defund m5d-scratch-read-value-fits (bank value)
  (and (m5d-scratch-value-fits bank value)
       (implies (eq bank :prob)
         (and (unsigned-byte-p 31 value) (<= value 1073741824)))))

(local
 (defthm m5d-scratch-read-width-includes-the-zero-reset-value
   (implies (m5d-scratch-type (car addr))
     (m5d-scratch-read-value-fits (car addr) (tp-read addr nil rom tape)))
   :hints (("Goal"
     :in-theory (enable tp-read tp-get m5d-scratch-value-fits m5d-scratch-type
                        m5d-scratch-read-value-fits signed-byte-p unsigned-byte-p integer-range-p)
     :do-not-induct t))
   :rule-classes nil))

(local
 (defthmd m5d-scratch-width-survives-integer-fix
  (implies (m5d-scratch-read-value-fits bank value)
    (m5d-scratch-read-value-fits bank (ifix value)))
  :hints (("Goal" :in-theory (enable m5d-scratch-read-value-fits m5d-scratch-value-fits
                                    signed-byte-p unsigned-byte-p integer-range-p)
    :do-not-induct t))))

(local
 (defthmd m5d-an-indexed-address-retains-its-bank-before-the-last-index
  (and (implies (consp (cdr addr)) (consp (butlast addr 1)))
       (implies (consp (butlast addr 1))
         (equal (car (butlast addr 1)) (car addr))))
  :hints (("Goal"
    :in-theory (e/d (butlast-redefinition) (butlast))
    :do-not-induct t))))

(local
 (defthmd m5d-ordinary-scratch-banks-are-original-ram
  (implies (m5d-scratch-type bank) (not (member-eq bank '(:rom :tape))))
  :hints (("Goal" :in-theory (enable m5d-scratch-type member-equal)))))

(local
 (defthmd m5d-scratch-original-write-preserves-any-typed-array-cell
  (let* ((bank (car addr)) (dst-bank (car dst)))
    (implies (and (consp (cdr addr)) (m5d-scratch-type bank)
                  (m5d-scratch-read-value-fits bank (tp-read addr ram rom tape))
                  (m5d-scratch-read-value-fits dst-bank value))
      (m5d-scratch-read-value-fits bank (tp-read addr (tp-write dst value ram) rom tape))))
  :hints (("Goal"
    :use (m5d-an-indexed-address-retains-its-bank-before-the-last-index
          (:instance m5d-an-indexed-address-retains-its-bank-before-the-last-index (addr dst))
          (:instance m5d-ordinary-scratch-banks-are-original-ram (bank (car addr)))
          (:instance m5d-scratch-width-survives-integer-fix (bank (car dst))))
    :in-theory (e/d (s14-scratch-read-after-real-m1-write) (butlast butlast-redefinition last ifix))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-in-range-fresh-clock-has-a-typed-destination-value
  (let* ((rom (stories260k-fixed-rom)) (full (tp-plan 0 (1+ limit)))
         (ram (m5d-fresh-block-prefix-ram rom tape full block index))
         (tx (tp-transaction (tp-decode (nth block full) index) ram rom tape)))
    (implies (and (natp block) (< block (len full)) (natp index) (< index (tp-count (nth block full)))
                  (natp limit) (< limit 128))
      (m5d-scratch-read-value-fits (car (nth 2 tx)) (nth 3 tx))))
  :hints (("Goal"
    :use ((:instance m5d-fresh-original-scratch-clock-is-at-a-legal-fitted-coordinate
            (rom (stories260k-fixed-rom)))
          (:instance m5d-fitted-every-scheduled-scratch-store-value-fits
            (pc (nth 0 (m5d-scratch-instruction-coordinate block index limit))) (age 0)
            (i (nth 1 (m5d-scratch-instruction-coordinate block index limit)))
            (j (nth 2 (m5d-scratch-instruction-coordinate block index limit)))
            (k (nth 3 (m5d-scratch-instruction-coordinate block index limit)))
            (ell (nth 4 (m5d-scratch-instruction-coordinate block index limit)))
            (pos (nth 5 (m5d-scratch-instruction-coordinate block index limit))))
          (:instance m5d-fitted-probability-store-is-the-original-positive-natural-word
            (pc (nth 0 (m5d-scratch-instruction-coordinate block index limit))) (age 0)
            (i (nth 1 (m5d-scratch-instruction-coordinate block index limit)))
            (j (nth 2 (m5d-scratch-instruction-coordinate block index limit)))
            (k (nth 3 (m5d-scratch-instruction-coordinate block index limit)))
            (ell (nth 4 (m5d-scratch-instruction-coordinate block index limit)))
            (pos (nth 5 (m5d-scratch-instruction-coordinate block index limit)))))
    :in-theory (union-theories '(m5d-scratch-read-value-fits m5d-scratch-write-fits
                     m5d-fitted-prefix-transaction s14-probability-p s14-integer-between
                     (:e equal))
                    (theory 'minimal-theory))
    :do-not-induct t))))

(local
 (defun m5d-scratch-prefix-induction (n)
   (if (zp n) nil (m5d-scratch-prefix-induction (1- n)))))

(local
 (defthmd m5d-scratch-every-instruction-of-a-fresh-block-preserves-the-cell-width
  (let* ((rom (stories260k-fixed-rom)) (full (tp-plan 0 (1+ limit)))
         (b (nth block full)) (bank (car addr)))
    (implies (and (natp limit) (< limit 128) (natp block) (< block (len full))
                  (natp index) (<= index (tp-count b)) (consp (cdr addr)) (m5d-scratch-type bank)
                  (m5d-scratch-read-value-fits bank
                    (tp-read addr (m5d-fresh-block-prefix-ram rom tape full block 0) rom tape)))
      (m5d-scratch-read-value-fits bank
        (tp-read addr (m5d-fresh-block-prefix-ram rom tape full block index) rom tape))))
  :hints (("Goal" :induct (m5d-scratch-prefix-induction index)
    :in-theory (disable m5d-scratch-full-fitted-plan-length))
   ("Subgoal *1/2"
    :use ((:instance m5d-fresh-reference-prefix-extends-by-the-literal-transaction
            (index (1- index)) (rom (stories260k-fixed-rom)) (full (tp-plan 0 (1+ limit))))
          (:instance m5d-scratch-in-range-fresh-clock-has-a-typed-destination-value
            (index (1- index)))
          (:instance m5d-scratch-original-write-preserves-any-typed-array-cell
            (ram (m5d-fresh-block-prefix-ram (stories260k-fixed-rom) tape (tp-plan 0 (1+ limit))
                                            block (1- index)))
            (rom (stories260k-fixed-rom))
            (dst (nth 2 (tp-transaction (tp-decode (nth block (tp-plan 0 (1+ limit))) (1- index))
                           (m5d-fresh-block-prefix-ram (stories260k-fixed-rom) tape (tp-plan 0 (1+ limit))
                                                       block (1- index))
                           (stories260k-fixed-rom) tape)))
            (value (nth 3 (tp-transaction (tp-decode (nth block (tp-plan 0 (1+ limit))) (1- index))
                             (m5d-fresh-block-prefix-ram (stories260k-fixed-rom) tape (tp-plan 0 (1+ limit))
                                                         block (1- index))
                             (stories260k-fixed-rom) tape)))))
    :do-not-induct t))))

(local
 (defthm m5d-scratch-literal-loop-product-is-natural
   (natp (tp-product dims))
   :hints (("Goal" :induct (tp-product dims)))
   :rule-classes :type-prescription))

(local
 (defthm m5d-scratch-literal-instruction-count-is-natural
   (natp (tp-count block))
   :hints (("Goal" :in-theory (enable tp-count)))
   :rule-classes :type-prescription))

(local
 (defthmd m5d-scratch-every-fresh-block-starts-with-typed-cells
  (let* ((rom (stories260k-fixed-rom)) (full (tp-plan 0 (1+ limit))) (bank (car addr)))
    (implies (and (natp limit) (< limit 128) (natp block) (<= block (len full))
                  (consp (cdr addr)) (m5d-scratch-type bank))
      (m5d-scratch-read-value-fits bank
        (tp-read addr (m5d-fresh-block-prefix-ram rom tape full block 0) rom tape))))
  :hints (("Goal" :induct (m5d-scratch-prefix-induction block)
    :in-theory (e/d (m5d-fresh-reference-prefix-starts-with-the-earlier-complete-blocks)
                    (m5d-scratch-full-fitted-plan-length)))
   ("Subgoal *1/2"
    :use ((:instance m5d-completing-one-reference-block-aligns-with-the-next-zero-offset
            (block (1- block)) (full (tp-plan 0 (1+ limit))) (rom (stories260k-fixed-rom)))
          (:instance m5d-scratch-every-instruction-of-a-fresh-block-preserves-the-cell-width
            (block (1- block)) (index (tp-count (nth (1- block) (tp-plan 0 (1+ limit)))))))
    :in-theory (disable m5d-scratch-full-fitted-plan-length tp-product)
    :do-not-induct t)
   ("Subgoal *1/1"
    :use ((:instance m5d-scratch-read-width-includes-the-zero-reset-value
            (rom (stories260k-fixed-rom))))
    :expand ((tp-run-plan nil nil (stories260k-fixed-rom) tape))
    :do-not-induct t))))

(defthmd m5d-fitted-every-ordinary-scratch-cell-has-its-width-at-every-live-site
  (let* ((rom (stories260k-fixed-rom)) (bank (car addr)) (ix (m5d-pc-index pc ell pos i j k))
         (ram (m5d-computational-prefix-at-site pc ix ell pos rom tape)))
    (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (consp (cdr addr)) (m5d-scratch-type bank))
      (m5d-scratch-read-value-fits bank (tp-read addr ram rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-a-legal-scratch-clock-prefix-is-a-fresh-original-block-prefix (rom (stories260k-fixed-rom)))
          (:instance m5d-scratch-every-fresh-block-starts-with-typed-cells
            (block (len (m5d-prior-clock-blocks pc ell pos))))
          (:instance m5d-scratch-every-instruction-of-a-fresh-block-preserves-the-cell-width
            (block (len (m5d-prior-clock-blocks pc ell pos))) (index (m5d-pc-index pc ell pos i j k))))
    :in-theory (union-theories '(m5d-hardware-coordinate-p m5d-live-coordinate-p natp (:e natp) (:type-prescription len))
                     (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd m5d-reached-every-selected-ordinary-scratch-read-value-fits
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref)) (bank (car addr)))
    (implies (and (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  (consp (cdr addr)) (m5d-scratch-type bank)
                  (assoc-equal addr (cadr (m5d-inflight rom ref))))
      (m5d-scratch-read-value-fits bank (tp-read addr (tp-get :ram ref) rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-reached-original-scratch-transaction-is-the-exact-fitted-prefix
            (rom (stories260k-fixed-rom)))
          (:instance m5d-fitted-every-ordinary-scratch-cell-has-its-width-at-every-live-site
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                       (stories260k-fixed-rom) (tp-reset) nil nil)))))
          (:instance m5d-selected-scratch-transaction-argument-is-the-original-read
            (decoded (tp-decode (m5d-source-block pc ell pos) (m5d-pc-index pc ell pos i j k)))
            (rom (stories260k-fixed-rom))
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos
                   (stories260k-fixed-rom)
                   (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                     (stories260k-fixed-rom) (tp-reset) nil nil)))))
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                       (stories260k-fixed-rom) (tp-reset) nil nil)))))
          (:instance m5d-selected-scratch-transaction-argument-is-the-original-read
            (decoded (tp-decode
                       (car (tp-get :plan (car (m5d-reference-cache-shadows-through history edge
                                                (stories260k-fixed-rom) (tp-reset) nil nil))))
                       (nfix (tp-get :index (car (m5d-reference-cache-shadows-through history edge
                                                  (stories260k-fixed-rom) (tp-reset) nil nil))))))
            (rom (stories260k-fixed-rom))
            (ram (tp-get :ram (car (m5d-reference-cache-shadows-through history edge
                                     (stories260k-fixed-rom) (tp-reset) nil nil))))
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                       (stories260k-fixed-rom) (tp-reset) nil nil))))))
    :in-theory (union-theories '(m5d-original-scratch-site-p m5d-fitted-prefix-transaction m5d-inflight
                     consp)
                    (theory 'minimal-theory))
    :do-not-induct t)))
