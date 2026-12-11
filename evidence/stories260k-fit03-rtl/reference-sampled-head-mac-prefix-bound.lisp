(in-package "ACL2")
(include-book "reference-sampled-head-mac-ram-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-partial-dot-bound"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(defund s03-reference-head-retired-columns (index row)
  (min 64 (max 0 (- index (* 64 row)))))

(local (defthmd s03-an-index-at-the-tied-row-and-column-advances-only-that-row
  (let ((index (+ col (* 64 row))))
    (implies (and (integerp row) (integerp probe) (unsigned-byte-p 6 col))
      (and (equal (s03-reference-head-retired-columns index row) col)
           (equal (s03-reference-head-retired-columns (1+ index) probe)
                  (if (equal probe row)
                      (1+ col)
                    (s03-reference-head-retired-columns index probe))))))
  :hints (("Goal"
           :cases ((< probe row) (equal probe row))
           :in-theory (enable s03-reference-head-retired-columns unsigned-byte-p integer-range-p min max)
           :do-not-induct t))))

(defthmd s03-the-reference-head-index-counts-the-retired-columns-at-every-row
  (implies (and (natp index) (integerp probe))
    (and (equal (s03-reference-head-retired-columns index (floor index 64)) (mod index 64))
         (equal (s03-reference-head-retired-columns (1+ index) probe)
                (if (equal probe (floor index 64))
                    (1+ (mod index 64))
                  (s03-reference-head-retired-columns index probe)))))
  :hints (("Goal"
           :use ((:instance s03-an-index-at-the-tied-row-and-column-advances-only-that-row
                            (row (floor index 64)) (col (mod index 64)))
                 (:instance floor-mod-elim (x index) (y 64))
                 (:instance mod-type (x index) (y 64)))
           :in-theory (e/d (natp unsigned-byte-p integer-range-p)
                           (floor mod floor-mod-elim mod-type s03-reference-head-retired-columns))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-reference-dot-bound-at-any-row-implies-a-signed-forty-bit-word
  (implies (s03-reference-head-partial-dot-fits-p columns dot)
    (signed-byte-p 40 dot))
  :hints (("Goal"
           :in-theory (enable s03-reference-head-partial-dot-fits-p signed-byte-p integer-range-p)
           :do-not-induct t)))

(make-event
  (let* ((next '(mv-nth 0 (ts-cycle pins edge rom s)))
         (index '(tp-get :index s))
         (age '(tp-get :age s))
         (row `(floor ,index 64))
         (col `(mod ,index 64))
         (tape '(tp-get :tape s))
         (ram '(tp-get :ram s))
         (old `(tp-read (list :logit probe) ,ram rom ,tape))
         (weight `(tp-read (list :rom :emb 0 ,row ,col) ,ram rom ,tape))
         (activation `(tp-read (list :n ,col) ,ram rom ,tape)))
    `(defthmd s03-each-released-reference-mac-clock-preserves-the-per-row-partial-dot-bound
       (implies (and (s03-reference-logit-pin-state-p rom pos s) (equal (car pins) 1)
                     (not (s03-sampled-reference-receives-clear-p s)) (unsigned-byte-p 9 probe)
                     (s03-reference-head-partial-dot-fits-p (s03-reference-head-retired-columns ,index probe) ,old)
                     (signed-byte-p 10 ,weight) (signed-byte-p 16 ,activation))
         (s03-reference-head-partial-dot-fits-p
          (s03-reference-head-retired-columns (if (equal ,age 7) (1+ ,index) ,index) probe)
          (tp-read (list :logit probe) (tp-get :ram ,next) rom (tp-get :tape ,next))))
       :hints (("Goal"
                :use (s03-the-actual-released-reference-mac-clock-updates-only-its-selected-logit-at-retirement
                      (:instance s03-the-reference-head-index-counts-the-retired-columns-at-every-row
                                 (index ,index))
                      (:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                 (field :tape))
                      (:instance s03-a-tied-reference-mac-advances-the-partial-dot-bound-without-forty-bit-overflow
                                 (column ,col) (dot ,old) (weight ,weight) (activation ,activation))
                      (:instance mod-type (x ,index) (y 64)))
                :cases ((equal probe ,row))
                :in-theory (e/d (s03-reference-logit-pin-state-p unsigned-byte-p integer-range-p natp)
                                (s03-reference-head-partial-dot-fits-p s03-reference-head-retired-columns
                                 signed-byte-p floor mod mod-type tp-get ts-cycle tp-read mv-nth))
                :do-not '(preprocess)
                :do-not-induct t)))))
