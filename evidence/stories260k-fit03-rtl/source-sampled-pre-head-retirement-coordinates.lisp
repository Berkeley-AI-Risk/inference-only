(in-package "SV")
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-refinement/cursor-refinement" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm stories260k-fit03-the-two-opening-instructions-have-the-required-intake-coordinates
  (implies (and (unsigned-byte-p 1 pc) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                (unsigned-byte-p 3 ell)
                (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit)))
    (and (equal j 0) (equal k 0) (equal ell 0)
         (implies (equal pc 0) (equal i 0))))
  :rule-classes nil)

(local (defthmd s03-the-first-instruction-in-a-pre-head-block-is-at-or-before-the-current-instruction
  (implies (acl2::m5d-hardware-coordinate-p pc ell pos limit)
    (and (natp (acl2::m5d-first-pc pc))
         (<= (acl2::m5d-first-pc pc) pc)))
  :hints (("Goal"
           :use ((:instance acl2::m5d-source-row-identifies-current-and-following-blocks
                            (acl2::pc pc) (acl2::ell ell) (acl2::pos pos)))
           :in-theory (e/d (acl2::m5d-hardware-coordinate-p acl2::m5d-row-law acl2::m5d-first-pc)
                           (acl2::m5d-layout acl2::m5d-source-region acl2::tp-layer acl2::tp-head))
           :do-not-induct t))))

(local (defthmd s03-the-decoded-terminal-age-is-the-last-clock-of-the-reference-block-instruction
  (implies (and (equal age (if (member-equal (car d) '(9 11)) 127 7))
                (m5d-clock-signals-p d pc ell pos))
           (equal (1+ age) (acl2::m5d-pc-slot pc ell pos)))
  :hints (("Goal"
           :in-theory (union-theories '(m5d-clock-signals-p (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-reference-retirement-target-is-an-intake-or-the-logit-clear-entry
  (let ((next (acl2::m5d-pc-target pc age i j k ell pos limit)))
    (implies (and (acl2::m5d-hardware-coordinate-p pc ell pos limit) (< pc 98)
                  (equal (1+ age) (acl2::m5d-pc-slot pc ell pos)))
      (and (equal (car next) 1) (equal (cadr next) 0)
           (unsigned-byte-p 8 (caddr next)) (<= (caddr next) 98)
           (equal (cadddr next) 0) (equal (nth 9 next) limit)
           (implies (equal (caddr next) 98)
             (equal next (list 1 0 98 0 0 0 0 0 limit limit))))))
  :hints (("Goal"
           :use (s03-the-first-instruction-in-a-pre-head-block-is-at-or-before-the-current-instruction)
           :in-theory (e/d (acl2::m5d-pc-target acl2::m5d-pc-class acl2::m5d-next-block-site
                            acl2::m5d-hardware-coordinate-p unsigned-byte-p integer-range-p)
                           (acl2::m5d-layout acl2::m5d-first-pc acl2::m5d-body-width acl2::m5d-within-block
                            acl2::m5d-pc-slot acl2::m5d-pc-dim))
           :do-not-induct t)
          ("Subgoal 1" :in-theory (enable (:e acl2::m5d-within-block) (:e acl2::m5d-body-width))))))

(defthmd stories260k-fit03-a-quiet-pre-head-retirement-advances-to-an-intake-or-the-head-boundary
  (let* ((cursor (list 1 0 pc age i j k ell pos limit))
         (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
         (row (s14-progress-row cursor 91)) (controls (car row)) (next (cadr row)))
    (implies (and (< pc 98) (s14-progress-domain cursor) (equal age last-age)
                  (equal (nth 5 controls) 0) (equal (nth 6 controls) 0))
      (and (equal (car next) 1) (equal (cadr next) 0)
           (unsigned-byte-p 8 (caddr next)) (<= (caddr next) 98)
           (equal (cadddr next) 0) (equal (nth 9 next) limit)
           (implies (equal (caddr next) 98)
             (equal next (list 1 0 98 0 0 0 0 0 limit limit))))))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 (:instance m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline (status 91))
                 (:instance s03-the-decoded-terminal-age-is-the-last-clock-of-the-reference-block-instruction
                            (d (s14-progress-decode pc pos)))
                 s03-the-reference-retirement-target-is-an-intake-or-the-logit-clear-entry)
           :in-theory (union-theories '(acl2::m5d-live-coordinate-p (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
