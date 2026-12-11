(in-package "SV")
(include-book "source-sampled-pre-head-slot-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-a-related-slot-entry-cursor-is-recovered-from-its-ten-words
  (b* ((prior (car frame))
       (cursor (s03-pre-head-saved-cursor prior)))
    (implies (s03-related-pre-head-slot-entry-p frame tail marks)
      (equal (list 1 0 (caddr cursor) 0 (nth 4 cursor) (nth 5 cursor)
                   (nth 6 cursor) (nth 7 cursor) (nth 8 cursor) (nth 9 cursor))
             cursor)))
  :hints (("Goal"
           :use ((:instance s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                            (prior (car frame)))
                 (:instance s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
                            (cursor (s03-pre-head-saved-cursor (car frame)))))
           :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-matched-pre-issue-intake-frame-p
                                        s14-progress-domain s03-cursor-in-launch-field-order
                                        s03-cursor-in-reference-field-order
                                        nth car-cons cdr-cons (:e len) (:e eql) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
