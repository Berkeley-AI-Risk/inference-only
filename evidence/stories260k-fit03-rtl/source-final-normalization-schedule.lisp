(in-package "SV")
(include-book "source-final-normalization-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-final-normalization-cursor-successor (pc age lane pos)
  (cond ((< age (if (member-equal pc '(93 96)) 127 7))
         (list 1 0 pc (1+ age) lane 0 0 0 pos pos))
        ((and (equal pc 91) (< lane 63))
         (list 1 0 91 0 (1+ lane) 0 0 0 pos pos))
        ((and (equal pc 97) (< lane 63))
         (list 1 0 94 0 (1+ lane) 0 0 0 pos pos))
        ((member-equal pc '(94 95 96))
         (list 1 0 (1+ pc) 0 lane 0 0 0 pos pos))
        (t (list 1 0 (1+ pc) 0 0 0 0 0 pos pos))))

(local (fgl::def-fgl-thm s03-the-quiet-final-normalization-clock-implements-the-eight-instruction-schedule
  (let ((cursor (list 1 0 pc age lane 0 0 0 pos pos)))
    (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 6 lane)
                  (unsigned-byte-p 7 pos) (<= 90 pc) (< pc 98)
                  (s14-progress-domain cursor))
      (let ((next (s03-final-normalization-cursor-successor pc age lane pos)))
        (and (equal (cadr (s14-progress-row cursor 91)) next)
             (s14-progress-domain next)))))
  :rule-classes nil))

(defthm stories260k-fit03-released-final-normalization-advances-the-actual-lane-and-slot-age-with-quiet-fault-checks
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (s03-pre-head-saved-cursor prior))
       (pc (nth 2 cursor))
       (expected (s03-final-normalization-cursor-successor pc (nth 3 cursor) (nth 4 cursor) (nth 8 cursor))))
    (implies (and (s14-progress-domain cursor) (<= 90 pc) (< pc 98)
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (and (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance s03-a-reached-final-normalization-cursor-is-a-six-bit-lane-with-one-fixed-tape-position
                            (saved prior))
                 s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (s03-pre-head-saved-cursor prior)))
                 stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                 (:instance s03-the-quiet-final-normalization-clock-implements-the-eight-instruction-schedule
                            (pc (nth 2 (s03-pre-head-saved-cursor prior)))
                            (age (nth 3 (s03-pre-head-saved-cursor prior)))
                            (lane (nth 4 (s03-pre-head-saved-cursor prior)))
                            (pos (nth 8 (s03-pre-head-saved-cursor prior)))))
           :in-theory (union-theories '(default-car nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
