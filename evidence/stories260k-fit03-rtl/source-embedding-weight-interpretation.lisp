(in-package "SV")
(include-book "source-head-tied-weight-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local (defun s03-signed-embedding-row-p (row)
  (if (endp row) (null row)
    (and (signed-byte-p 10 (car row)) (s03-signed-embedding-row-p (cdr row))))))

(local (defun s03-signed-embedding-matrix-p (rows)
  (if (endp rows) (null rows)
    (and (s03-signed-embedding-row-p (car rows)) (s03-signed-embedding-matrix-p (cdr rows))))))

(local (defthmd s03-the-pinned-embedding-matrix-has-only-signed-ten-bit-coefficients
  (s03-signed-embedding-matrix-p (s03-reference-embedding-rows))
  :hints (("Goal" :in-theory (union-theories '((:e s03-signed-embedding-matrix-p)
                                               (:e s03-reference-embedding-rows))
                                             (theory 'minimal-theory))))))

(local (defthm s03-reading-within-a-checked-embedding-row-returns-a-signed-ten-bit-word
  (implies (and (s03-signed-embedding-row-p row) (natp lane) (< lane (len row)))
    (signed-byte-p 10 (nth lane row)))
  :hints (("Goal" :induct (nth lane row) :in-theory (enable len nth)))
  :rule-classes nil))

(local (defthm s03-reading-within-a-checked-embedding-matrix-selects-a-checked-row
  (implies (and (s03-signed-embedding-matrix-p rows) (natp token) (< token (len rows)))
    (s03-signed-embedding-row-p (nth token rows)))
  :hints (("Goal" :induct (nth token rows) :in-theory (enable len nth)))
  :rule-classes nil))

(local (defthmd s03-a-missing-reference-embedding-word-is-zero-and-a-present-word-is-signed-ten-bit
  (implies (and (natp token) (natp lane) (s03-signed-embedding-matrix-p rows))
    (signed-byte-p 10 (ifix (nth lane (nth token rows)))))
  :hints (("Goal" :cases ((< token (len rows)) (< lane (len (nth token rows))))
           :use ((:instance s03-reading-within-a-checked-embedding-row-returns-a-signed-ten-bit-word
                            (row (nth token rows)))
                 s03-reading-within-a-checked-embedding-matrix-selects-a-checked-row)
           :in-theory (enable acl2::nth-when-too-large-cheap ifix unsigned-byte-p signed-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-the-reference-embedding-address-decodes-to-the-pinned-matrix-entry
  (equal (acl2::tp-read (list :rom :emb 0 token lane) ram (acl2::stories260k-fixed-rom) tape)
         (ifix (nth lane (nth token (s03-reference-embedding-rows)))))
  :hints (("Goal"
           :in-theory (e/d (acl2::tp-read s03-reference-embedding-rows nth)
                           (acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)
                            (:e s03-reference-embedding-rows)))))))

(defthmd s03-the-fitted-embedding-coefficient-sign-extends-to-the-exact-reference-activation
  (let ((coefficient (acl2::tp-read (list :rom :emb 0 token lane) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (natp token) (natp lane))
      (and (signed-byte-p 10 coefficient)
           (equal (logext 10 (loghead 10 coefficient)) coefficient))))
  :hints (("Goal"
           :use (s03-the-pinned-embedding-matrix-has-only-signed-ten-bit-coefficients
                 s03-the-reference-embedding-address-decodes-to-the-pinned-matrix-entry
                 (:instance s03-a-missing-reference-embedding-word-is-zero-and-a-present-word-is-signed-ten-bit
                            (rows (s03-reference-embedding-rows))))
           :in-theory (e/d (bitops::cancel-loghead-under-logext acl2::logext-identity)
                           (acl2::tp-read s03-reference-embedding-rows (:e s03-reference-embedding-rows)
                            acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
           :do-not-induct t)))
