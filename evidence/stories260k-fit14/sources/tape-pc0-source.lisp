(in-package "ACL2")
(include-book "kv-clock-source" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))
(local (defthmd m5d-first-tape-block
 (equal (m5d-source-block 0 ell pos) (tp-block nil '((:copy (:token) (:tape pos))) 0 pos))
 :hints (("Goal" :in-theory (e/d (m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
       m5d-prefix-blocks tp-position take nthcdr) (tp-layers tp-layer tp-head m5d-layout tp-block))))))
(local (defthmd m5d-copy-token-decodes-at-every-counter
 (implies (natp pos)
  (equal (tp-transaction (tp-decode (tp-block nil '((:copy (:token) (:tape pos))) 0 pos) counter) ram rom tape)
      (list :copy (list (list (list :tape pos) (ifix (nth pos tape)))) '(:token) (ifix (nth pos tape)))))
 :hints (("Goal" :in-theory (e/d (tp-transaction tp-decode tp-block tp-get tp-loop-env tp-read tp-address tp-indices tp-index tp-args tp-value) (mod floor nth)) :do-not-induct t))))
(defthmd m5d-literal-pc-zero-is-the-m1-tape-to-token-copy
 (implies (natp pos)
  (equal (m5d-cursor-transaction 0 i j k ell pos ram rom tape)
      (list :copy (list (list (list :tape pos) (ifix (nth pos tape)))) '(:token) (ifix (nth pos tape)))))
 :hints (("Goal" :in-theory (union-theories '(m5d-cursor-transaction m5d-first-tape-block m5d-copy-token-decodes-at-every-counter) (theory 'minimal-theory)))))

