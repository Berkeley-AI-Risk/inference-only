(in-package "SV")
(include-book "source-sampled-parser-saved-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-pin-transition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-zero-saved-parser-index-represents-the-empty-reference-prefix
  (implies (equal (nth 0 (s03-saved-parser-and-counters saved)) 0)
    (s03-saved-parser-matches-reference-p saved nil wait))
  :hints (("Goal"
           :in-theory (union-theories '(s03-saved-parser-matches-reference-p
                                        s03-parser-prefix-matches-registers-p
                                        (:e s03-parser-prefix-p) (:e len) (:e car) (:e cdr)
                                        (:e consp) (:e <) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-a-physical-reply-or-in-progress-send-keeps-the-next-saved-parser-defined-and-empty
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common)))
    (implies (and (s03-parser-inputs-defined-at-clock-p pre)
                  (or (equal (s260-pin "sending" pre) 1) (equal (s260-pin "respond" pre) 1)))
      (and (s03-saved-parser-fields-defined-p next)
           (s03-saved-parser-matches-reference-p next nil 0))))
  :hints (("Goal"
           :use (s03-the-clocked-source-parser-keeps-defined-saved-fields-and-clears-the-index-during-replies
                 (:instance s03-a-zero-saved-parser-index-represents-the-empty-reference-prefix
                            (saved (mv-nth 0 (s03-configured-source-edge prior pins common))) (wait 0)))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
