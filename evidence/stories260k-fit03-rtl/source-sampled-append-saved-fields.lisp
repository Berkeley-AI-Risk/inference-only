(in-package "SV")
(include-book "source-sampled-saved-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reply-parser"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-measured-append-reply-asserts-the-parser-response-contact
  (implies (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 1 0 0 1 0 #x80))
    (equal (s260-pin "respond" pre) 1))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e equal) (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-typed-physical-append-clock-advances-length-and-empties-the-saved-parser
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       (old-length (s260-pin "length" pre))
       (old-cached (s260-pin "cached" pre))
       (new (s03-saved-parser-and-counters next)))
    (implies (and (s03-parser-inputs-defined-at-clock-p pre)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "done" pre) 0)
                  (< old-length 255)
                  (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 1 0 0 1 0 #x80)))
      (and (equal (nth 6 new) (1+ old-length))
           (equal (nth 7 new) old-cached)
           (s03-saved-parser-fields-defined-p next)
           (s03-saved-parser-matches-reference-p next nil 0))))
  :hints (("Goal"
           :use (s03-the-next-saved-tape-counts-follow-the-physical-reset-clear-done-and-append-contacts
                 s03-a-physical-reply-or-in-progress-send-keeps-the-next-saved-parser-defined-and-empty
                 (:instance s03-a-measured-append-reply-asserts-the-parser-response-contact
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))))
           :in-theory (union-theories '(s03-reference-tape-counter-clock
                                        (:e nth) (:e equal) cons-equal)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
