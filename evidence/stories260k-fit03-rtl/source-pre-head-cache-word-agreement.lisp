(in-package "SV")
(include-book "source-pre-head-cache-read-saved-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defun s03-cache-compare-low-bits (count word reference)
  (if (zp count) t
    (and (equal (4vec-part-select (1- count) 1 word) (4vec-part-select (1- count) 1 reference))
         (s03-cache-compare-low-bits (1- count) word reference)))))

(local (fgl::def-fgl-thm s03-sixteen-matching-cache-bits-determine-both-four-state-components
  (implies (and (unsigned-byte-p 16 upper) (unsigned-byte-p 16 lower) (unsigned-byte-p 16 reference))
    (equal (s03-cache-compare-low-bits 16 (4vec upper lower) reference)
           (and (equal upper reference) (equal lower reference))))
  :rule-classes nil))

(defun-sk s03-cache-word-bits-match-reference-p (word reference)
  (forall bit
    (implies (unsigned-byte-p 4 bit)
      (equal (4vec-part-select bit 1 word) (4vec-part-select bit 1 reference)))))
(in-theory (disable s03-cache-word-bits-match-reference-p
                    s03-cache-word-bits-match-reference-p-necc))

(local (defthmd s03-matching-cache-word-bits-satisfy-each-bounded-comparison
  (implies (and (natp count) (<= count 16) (s03-cache-word-bits-match-reference-p word reference))
    (s03-cache-compare-low-bits count word reference))
  :hints (("Goal" :induct (s03-cache-compare-low-bits count word reference))
          ("Subgoal *1/3"
           :use ((:instance s03-cache-word-bits-match-reference-p-necc (bit (1- count))))
           :in-theory (enable s03-cache-compare-low-bits unsigned-byte-p integer-range-p)))))

(defthm s03-a-sixteen-bit-cache-word-with-matching-bits-is-the-encoded-reference
  (implies (and (4vec-p word) (unsigned-byte-p 16 (4vec->upper word))
                (unsigned-byte-p 16 (4vec->lower word)) (unsigned-byte-p 16 reference)
                (s03-cache-word-bits-match-reference-p word reference))
    (equal word reference))
  :hints (("Goal"
           :use ((:instance s03-matching-cache-word-bits-satisfy-each-bounded-comparison (count 16))
                 (:instance s03-sixteen-matching-cache-bits-determine-both-four-state-components
                            (upper (4vec->upper word)) (lower (4vec->lower word)))
                 (:instance 4vec-elim (x word)))
           :in-theory (union-theories '(4vec acl2::lifix acl2::ifix-when-integerp
                                        unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthmd s03-the-packed-saved-cache-word-has-two-sixteen-bit-components
  (let ((word (s03-cache-saved-half-read-word bank half saved)))
    (and (4vec-p word) (unsigned-byte-p 16 (4vec->upper word)) (unsigned-byte-p 16 (4vec->lower word))))
  :hints (("Goal"
           :in-theory (e/d (s03-cache-saved-half-read-word 4vec-concat
                            bitops::unsigned-byte-p-of-loghead)
                           (loghead logapp)))))
