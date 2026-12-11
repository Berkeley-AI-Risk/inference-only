(in-package "SV")
(include-book "source-pre-head-scratch-reference-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-pre-head-cache-logical-key-p (key)
  (and (true-listp key) (equal (len key) 4) (member-equal (car key) '(:kc :vc))
       (unsigned-byte-p 3 (nth 1 key)) (< (nth 1 key) 5)
       (unsigned-byte-p 7 (nth 2 key)) (unsigned-byte-p 5 (nth 3 key))))

(local (fgl::def-fgl-thm s03-the-layer-time-and-lane-pack-uniquely-into-the-cache-address
  (implies (and (unsigned-byte-p 3 ell) (< ell 5)
                (unsigned-byte-p 7 time) (unsigned-byte-p 5 lane)
                (unsigned-byte-p 3 other-ell) (< other-ell 5)
                (unsigned-byte-p 7 other-time) (unsigned-byte-p 5 other-lane))
    (let ((address (+ (* 4096 ell) (* 32 time) lane))
          (other-address (+ (* 4096 other-ell) (* 32 other-time) other-lane)))
      (and (unsigned-byte-p 15 address) (< address 20480)
           (equal (equal address other-address)
                  (and (equal ell other-ell) (equal time other-time) (equal lane other-lane))))))
  :rule-classes nil))

(defthmd s03-a-logical-cache-key-reconstructs-from-its-four-coordinates
  (implies (s03-pre-head-cache-logical-key-p key)
    (equal (list (car key) (nth 1 key) (nth 2 key) (nth 3 key)) key))
  :hints (("Goal"
           :use ((:instance acl2::car-cdr-elim (x key))
                 (:instance acl2::car-cdr-elim (x (cdr key)))
                 (:instance acl2::car-cdr-elim (x (cddr key)))
                 (:instance acl2::car-cdr-elim (x (cdddr key))))
           :expand ((len key) (len (cdr key)) (len (cddr key)) (len (cdddr key))
                    (true-listp key) (true-listp (cdr key)) (true-listp (cddr key))
                    (true-listp (cdddr key)) (true-listp (cddddr key)))
           :in-theory (enable s03-pre-head-cache-logical-key-p nth)
           :do-not '(eliminate-destructors generalize))))

(defthmd s03-a-logical-cache-key-fits-in-the-physical-address-and-its-bank-distinguishes-it
  (implies (and (s03-pre-head-cache-logical-key-p key)
                (s03-pre-head-cache-logical-key-p other))
    (and (unsigned-byte-p 15 (s14-flat-address key))
         (< (s14-flat-address key) 20480)
         (equal (and (equal (car key) (car other))
                     (equal (s14-flat-address key) (s14-flat-address other)))
                (equal key other))))
  :hints (("Goal"
           :use (s03-a-logical-cache-key-reconstructs-from-its-four-coordinates
                 (:instance s03-a-logical-cache-key-reconstructs-from-its-four-coordinates (key other))
                 (:instance s03-the-layer-time-and-lane-pack-uniquely-into-the-cache-address
                            (ell (nth 1 key)) (time (nth 2 key)) (lane (nth 3 key))
                            (other-ell (nth 1 other)) (other-time (nth 2 other)) (other-lane (nth 3 other))))
           :in-theory (union-theories '(s03-pre-head-cache-logical-key-p s14-flat-address
                                        member-equal eq cons-equal car-cons cdr-cons (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-reference-cache-read-changes-exactly-when-its-key-is-written
  (implies (and (s03-pre-head-cache-logical-key-p key) (consp dest) (true-listp dest))
    (equal (acl2::tp-read key (acl2::tp-write dest value ram) nil nil)
           (if (equal key dest) (ifix value) (acl2::tp-read key ram nil nil))))
  :hints (("Goal"
           :use ((:instance acl2::s14-scratch-read-after-real-m1-write (acl2::addr key) (acl2::dst dest)
                            (acl2::value value) (acl2::ram ram) (acl2::rom nil) (acl2::tape nil))
                 s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index
                 (:instance s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index (key dest)))
           :in-theory (e/d (s03-pre-head-cache-logical-key-p member-equal)
                           (acl2::tp-read acl2::tp-write butlast last))
           :do-not-induct t)))

(defthmd s03-the-encoded-physical-result-has-the-reference-bits-at-cache-width
  (implies (unsigned-byte-p 4 bit)
    (equal (4vec-part-select bit 1 (loghead 64 value))
           (4vec-part-select bit 1 (ifix value))))
  :hints (("Goal"
           :in-theory (e/d (4vec-part-select 4vec-rsh 4vec-shift-core 4vec-zero-ext
                            4vec 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-p-when-integerp
                            unsigned-byte-p integer-range-p)
                           (loghead logtail)))))
