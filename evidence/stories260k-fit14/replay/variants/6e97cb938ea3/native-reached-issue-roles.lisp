(in-package "SV")

(include-book "native-reached-issue-common"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defun s14-issue-fast-word-widths-p (fields)
   (if (endp fields) t
     (and (integerp (cadar fields)) (<= 1 (cadar fields)) (<= (cadar fields) 64)
          (s14-issue-fast-word-widths-p (cdr fields))))))

(local
 (defthmd s14-issue-one-packed-width-is-within-the-signed-word
   (implies (and (s14-issue-fast-word-widths-p fields) (assoc-equal key fields))
     (and (integerp (cadr (assoc-equal key fields)))
          (<= 1 (cadr (assoc-equal key fields)))
          (<= (cadr (assoc-equal key fields)) 64)))
   :hints (("Goal" :induct (len fields)
     :in-theory (enable s14-issue-fast-word-widths-p assoc-equal)))))

(local
 (defthmd s14-issue-logext-of-any-listed-source-is-signed64
   (signed-byte-p 64 (logext (cadr (assoc-equal key acl2::*s14-fast-native-source-fields*)) x))
   :hints (("Goal"
     :cases ((assoc-equal key acl2::*s14-fast-native-source-fields*))
     :use ((:instance s14-issue-one-packed-width-is-within-the-signed-word
              (fields acl2::*s14-fast-native-source-fields*))
           (:instance bitops::signed-byte-p-of-logext
              (bitops::size1 64) (bitops::size (cadr (assoc-equal key acl2::*s14-fast-native-source-fields*)))
              (bitops::i x)))
     :in-theory (e/d ((:e s14-issue-fast-word-widths-p) posp)
                      (signed-byte-p logext assoc-equal))
     :do-not-induct t))))

(local
 (defthmd s14-issue-unsigned-small-source-fits-both-64-bit-domains
   (implies (or (unsigned-byte-p 31 x) (unsigned-byte-p 9 x))
     (and (signed-byte-p 64 x) (unsigned-byte-p 64 x)))
   :hints (("Goal" :in-theory (enable unsigned-byte-p signed-byte-p integer-range-p)))))

(defthmd s14-decoded-age-two-source-role-is-a-signed64-value
  (signed-byte-p 64 (s14-fast-role-value role payload))
  :hints (("Goal"
    :use ((:instance s14-issue-logext-of-any-listed-source-is-signed64
            (key (cadr (assoc-eq (s14-role-name role) *s14-fast-source-map*)))
            (x (s14-fast-source-word (cadr (assoc-eq (s14-role-name role) *s14-fast-source-map*)) payload))))
    :in-theory (e/d (s14-fast-role-value s14-fast-source-word
                     bitops::signed-byte-p-of-logext bitops::unsigned-byte-p-of-loghead
                     s14-issue-unsigned-small-source-fits-both-64-bit-domains)
                    (signed-byte-p unsigned-byte-p loghead logext assoc-equal))
    :do-not-induct t)))

(defthmd s14-decoded-age-two-exp-role-is-an-unsigned64-value
  (unsigned-byte-p 64 (s14-fast-role-value :exp payload))
  :hints (("Goal"
    :in-theory (e/d (s14-fast-role-value s14-role-name s14-fast-source-word
                     bitops::unsigned-byte-p-of-loghead)
                    (unsigned-byte-p loghead))
    :do-not-induct t)))

(defthmd s14-first-three-selected-issue-words-have-their-decoded-widths
  (let ((words (s14-fast-role-values roles payload)))
    (and (implies (consp roles) (signed-byte-p 64 (nth 0 words)))
         (implies (and (consp roles) (consp (cdr roles))) (signed-byte-p 64 (nth 1 words)))
         (implies (and (consp roles) (consp (cdr roles)) (consp (cddr roles)))
                  (signed-byte-p 64 (nth 2 words)))
         (implies (and (consp roles) (consp (cdr roles)) (equal (cadr roles) :exp))
                  (unsigned-byte-p 64 (nth 1 words)))))
  :hints (("Goal"
    :cases ((consp roles) (consp (cdr roles)) (consp (cddr roles)))
    :expand ((s14-fast-role-values roles payload)
             (s14-fast-role-values (cdr roles) payload)
             (s14-fast-role-values (cddr roles) payload))
    :in-theory (union-theories '(s14-decoded-age-two-source-role-is-a-signed64-value
           s14-decoded-age-two-exp-role-is-an-unsigned64-value
           nth endp (:e zp) (:e binary-+) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t)))

