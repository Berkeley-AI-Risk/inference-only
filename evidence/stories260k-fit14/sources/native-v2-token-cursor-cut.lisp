; The first block cannot consume a retained token before its PC1 prefetch.
(in-package "ACL2")

(include-book "cursor-transition" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund m5d-token-latch-needed-by-cursor-p (view)
  (and (equal (car view) 1)
       (or (< 1 (nth 2 view))
           (and (equal (nth 2 view) 1) (posp (nth 3 view))))))

(defthmd m5d-pc-zero-advances-before-the-first-use-of-the-retained-token
  (not (m5d-token-latch-needed-by-cursor-p (m5d-pc-target 0 age i j k ell pos limit)))
  :hints (("Goal"
    :in-theory (union-theories '(m5d-token-latch-needed-by-cursor-p m5d-pc-target m5d-pc-class
          (:e m5d-within-block) (:e m5d-body-width) (:e m5d-first-pc)
          m5d-next-block-site nth posp (:e posp)
          (:e zp) (:e <) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t)))
