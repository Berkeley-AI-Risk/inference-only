(in-package "SV")
(include-book "source-fit03-weight-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rom/native-rom" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defund s03-reference-embedding-rows ()
  (car (acl2::tp-get :emb (acl2::stories260k-fixed-rom))))

(defun s03-first-64-word-blocks-match-rows (words rows)
  (declare (xargs :measure (len rows)))
  (if (endp rows) t
    (and (equal (take 64 words) (car rows))
         (s03-first-64-word-blocks-match-rows (nthcdr 64 words) (cdr rows)))))

(defund s03-fit03-tied-embedding-image-checked-p ()
  (let ((rows (s03-reference-embedding-rows)))
    (and (equal (len rows) 512)
         (s03-first-64-word-blocks-match-rows (s260-trained-rom-words :weights) rows))))

(local (defthmd s03-the-archived-weight-image-starts-with-the-reference-embedding-matrix
  (s03-fit03-tied-embedding-image-checked-p)
  :hints (("Goal" :in-theory (union-theories '((:e s03-fit03-tied-embedding-image-checked-p))
                                            (theory 'minimal-theory))))))

(local (defun s03-drop-one-row-and-one-trained-weight-block (row words rows)
  (declare (xargs :measure (nfix row)))
  (if (zp row) (list words rows)
    (s03-drop-one-row-and-one-trained-weight-block (1- row) (nthcdr 64 words) (cdr rows)))))

(local (defthmd s03-a-word-in-a-checked-block-is-the-corresponding-row-column
  (implies (and (natp row) (< row (len rows)) (natp col) (< col 64)
                (s03-first-64-word-blocks-match-rows words rows))
    (equal (nth (+ (* 64 row) col) words) (nth col (nth row rows))))
  :hints (("Goal"
           :induct (s03-drop-one-row-and-one-trained-weight-block row words rows)
           :in-theory (e/d (s03-first-64-word-blocks-match-rows len acl2::nth-of-take)
                           (take nthcdr)))
          ("Subgoal *1/2"
           :use ((:instance acl2::nth-of-nthcdr (n (+ (* 64 (1- row)) col)) (m 64) (x words))))
          ("Subgoal *1/1" :use ((:instance acl2::nth-of-take (i col) (n 64) (l words)))))))

(local (defthmd s03-the-reference-tied-coefficient-reads-the-matrix-entry
  (equal (acl2::tp-read (list :rom :emb 0 row col) ram (acl2::stories260k-fixed-rom) tape)
         (ifix (nth col (nth row (s03-reference-embedding-rows)))))
  :hints (("Goal" :in-theory (enable acl2::tp-read s03-reference-embedding-rows nth)))))

(defthm stories260k-fit03-every-trained-tied-weight-image-word-matches-its-vocabulary-row-and-activation-column
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 col))
    (equal (loghead 10 (nth (+ (* 64 row) col) (s260-trained-rom-words :weights)))
           (loghead 10 (acl2::tp-read (list :rom :emb 0 row col) ram (acl2::stories260k-fixed-rom) tape))))
  :hints (("Goal"
           :use (s03-the-archived-weight-image-starts-with-the-reference-embedding-matrix
                 s03-the-reference-tied-coefficient-reads-the-matrix-entry
                 (:instance s03-a-word-in-a-checked-block-is-the-corresponding-row-column
                            (words (s260-trained-rom-words :weights)) (rows (s03-reference-embedding-rows))))
           :in-theory (e/d (s03-fit03-tied-embedding-image-checked-p unsigned-byte-p integer-range-p natp)
                           (acl2::tp-read acl2::stories260k-fixed-rom s03-reference-embedding-rows
                            s260-trained-rom-words s03-first-64-word-blocks-match-rows nth loghead))))
  :rule-classes nil)
