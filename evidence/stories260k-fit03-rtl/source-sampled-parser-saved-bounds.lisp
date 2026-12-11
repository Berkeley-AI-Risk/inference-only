(in-package "SV")
(include-book "source-sampled-parser-cut-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-first-six-output-probes-are-exactly-the-saved-parser-word-probes
  (let ((post-words (s03-measured-paths *s03-parser-output-state-paths* post))
        (saved-words (s03-measured-paths *s03-parser-and-counter-paths* post)))
    (and (equal (nth 0 post-words) (nth 0 saved-words))
         (equal (nth 1 post-words) (nth 1 saved-words))
         (equal (nth 2 post-words) (nth 2 saved-words))
         (equal (nth 3 post-words) (nth 3 saved-words))
         (equal (nth 4 post-words) (nth 4 saved-words))
         (equal (nth 5 post-words) (nth 5 saved-words))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-clocked-source-parser-keeps-defined-saved-fields-and-clears-the-index-during-replies
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common)))
    (implies (s03-parser-inputs-defined-at-clock-p pre)
      (and (s03-saved-parser-fields-defined-p next)
           (implies (or (equal (s260-pin "sending" pre) 1) (equal (s260-pin "respond" pre) 1))
                    (equal (nth 0 (s03-saved-parser-and-counters next)) 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                 (:instance s03-the-exact-clocked-parser-probes-keep-defined-fields-and-the-settings-deadline
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-first-six-output-probes-are-exactly-the-saved-parser-word-probes
                            (post (mv-nth 2 (s03-configured-source-edge prior pins common)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-saved-parser-fields-defined-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
