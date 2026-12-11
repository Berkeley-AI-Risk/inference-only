(in-package "SV")
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-final-normalization-has-one-coordinate-loop-with-at-most-64-lanes
  (implies (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98) (unsigned-byte-p 7 pos))
    (let ((decode (s14-progress-decode pc pos)))
      (and (equal (nth 3 decode) (if (member-equal pc '(90 92 93)) 1 64))
           (equal (nth 4 decode) 1)
           (equal (nth 5 decode) 1))))
  :rule-classes nil))

(local (defthm s03-a-final-normalization-progress-tuple-has-bounded-lane-and-singleton-remaining-coordinates
  (implies (and (s14-progress-domain (list busy fault pc age lane j k ell pos limit))
                (<= 90 pc) (< pc 98))
    (and (equal busy 1) (equal fault 0) (unsigned-byte-p 6 lane)
         (equal j 0) (equal k 0) (equal ell 0) (equal limit pos)))
  :hints (("Goal"
           :use s03-final-normalization-has-one-coordinate-loop-with-at-most-64-lanes
           :in-theory (e/d (s14-progress-domain unsigned-byte-p integer-range-p)
                           (s14-progress-decode (s14-progress-decode)))
           :do-not-induct t))
  :rule-classes nil))

(defthmd s03-a-reached-final-normalization-cursor-is-a-six-bit-lane-with-one-fixed-tape-position
  (let ((cursor (s03-pre-head-saved-cursor saved)))
    (implies (and (s14-progress-domain cursor)
                  (<= 90 (nth 2 cursor)) (< (nth 2 cursor) 98))
      (and (unsigned-byte-p 6 (nth 4 cursor))
           (equal cursor (list 1 0 (nth 2 cursor) (nth 3 cursor) (nth 4 cursor) 0 0 0
                               (nth 8 cursor) (nth 8 cursor))))))
  :hints (("Goal"
           :use ((:instance s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words (prior saved))
                 (:instance s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
                            (cursor (s03-pre-head-saved-cursor saved)))
                 (:instance s03-a-final-normalization-progress-tuple-has-bounded-lane-and-singleton-remaining-coordinates
                            (busy (car (s03-pre-head-saved-cursor saved))) (fault (nth 1 (s03-pre-head-saved-cursor saved)))
                            (pc (nth 2 (s03-pre-head-saved-cursor saved))) (age (nth 3 (s03-pre-head-saved-cursor saved)))
                            (lane (nth 4 (s03-pre-head-saved-cursor saved))) (j (nth 5 (s03-pre-head-saved-cursor saved)))
                            (k (nth 6 (s03-pre-head-saved-cursor saved))) (ell (nth 7 (s03-pre-head-saved-cursor saved)))
                            (pos (nth 8 (s03-pre-head-saved-cursor saved))) (limit (nth 9 (s03-pre-head-saved-cursor saved)))))
           :in-theory (union-theories '(s03-cursor-in-reference-field-order s03-cursor-in-launch-field-order
                                        nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
