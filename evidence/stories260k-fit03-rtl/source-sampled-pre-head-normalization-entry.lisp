(in-package "SV")
(include-book "source-sampled-pre-head-slot-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-pre-head-plan-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-first-final-normalization-intake-has-no-loop-offset
  (implies (and (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                (s14-progress-domain (list 1 0 90 0 i j k ell pos limit)))
    (equal (list i j k ell pos) (list 0 0 0 0 limit)))
  :rule-classes nil))

(defthmd stories260k-fit03-the-reached-pc90-slot-contains-the-exact-reference-normalization-start
  (b* (((list prior & & sampled) frame)
       (cursor (s03-pre-head-saved-cursor prior))
       (pos (nth 9 cursor)))
    (implies (and (s03-related-pre-head-slot-entry-p frame tail marks)
                  (equal (caddr cursor) 90))
      (and (equal cursor (list 1 0 90 0 0 0 0 0 pos pos))
           (equal (acl2::tp-get :index sampled) 0)
           (equal (acl2::tp-get :age sampled) 0)
           (equal (acl2::tp-get :plan sampled)
                  (append (acl2::tp-rms :final :x 64 0 pos)
                          (list (acl2::s03-reference-head-clear-block pos)
                                (acl2::s03-reference-head-logit-block pos)))))))
  :hints (("Goal"
           :use ((:instance s03-the-first-final-normalization-intake-has-no-loop-offset
                            (i (nth 4 (s03-pre-head-saved-cursor (car frame))))
                            (j (nth 5 (s03-pre-head-saved-cursor (car frame))))
                            (k (nth 6 (s03-pre-head-saved-cursor (car frame))))
                            (ell (nth 7 (s03-pre-head-saved-cursor (car frame))))
                            (pos (nth 8 (s03-pre-head-saved-cursor (car frame))))
                            (limit (nth 9 (s03-pre-head-saved-cursor (car frame)))))
                 (:instance s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                            (prior (car frame)))
                 (:instance s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
                            (cursor (s03-pre-head-saved-cursor (car frame))))
                 (:instance acl2::stories260k-fit03-the-first-sampled-normalization-clock-starts-the-final-rms-then-clear-and-mac-plan
                            (acl2::sampled (cadddr frame)) (acl2::greedy (car (cddddr frame)))
                            (acl2::tail tail) (acl2::pos (nth 9 (s03-pre-head-saved-cursor (car frame))))))
           :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-matched-pre-issue-intake-frame-p
                                        s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        acl2::s03-sampled-core-fresh-shadow-p s14-progress-domain
                                        s03-cursor-in-launch-field-order s03-cursor-in-reference-field-order
                                        nth car-cons cdr-cons cons-equal (:e binary-+) (:e zp) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
