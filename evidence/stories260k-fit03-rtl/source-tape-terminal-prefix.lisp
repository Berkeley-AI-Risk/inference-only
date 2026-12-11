(in-package "SV")
(include-book "source-tape-prefix-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-terminal-write-probes-denote-the-actual-current-and-next-saved-tape
  (b* (((mv next pre post) (s03-trained-work-edge prior pins))
       (inputs (s03-measured-tape-primitive-inputs pre)))
    (and (equal (svex-env-lookup "ram" inputs) (s03-saved-physical-tape-array prior))
         (equal (car (s03-measured-paths *s03-tape-next-ports* post)) (s03-saved-physical-tape-array next))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-array-path*) (common (s260-source-configuration))))
           :in-theory (e/d (s03-trained-work-edge s03-measured-tape-primitive-inputs
                            s03-measured-paths s03-saved-physical-tape-array
                            svex-env-lookup-of-cons-split pairlis$ (:e s03-contact-saved-state-check-p))
                           (svex-env-lookup svexlist-eval s03-work-edge s03-source-edge-environment
                            s03-work-low-equations))))))

(local (defthm s03-a-written-end-position-and-framed-prefix-give-the-appended-logical-word
  (implies (and (natp probe) (< probe (len (append tape (list token))))
                (equal next-word (if (equal probe (len tape)) token prior-word))
                (implies (< probe (len tape)) (equal prior-word (nth probe tape))))
    (equal next-word (nth probe (append tape (list token)))))
  :hints (("Goal" :in-theory (enable acl2::len-of-append acl2::nth-of-append)))
  :rule-classes nil))

(local (defthmd s03-the-logical-terminal-tape-prefix-fits-the-ram-address-and-counter-widths
  (implies (and (natp probe) (< probe (len (append tape (list token)))) (< (len tape) 128))
    (and (unsigned-byte-p 11 probe) (unsigned-byte-p 8 (len tape))))
  :hints (("Goal" :in-theory (enable acl2::len-of-append unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-a-physical-sample-commit-extends-the-matching-logical-tape-by-its-winner
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (cut (s03-terminal-tape-cut-inputs pre))
       (tape-ports (s03-measured-tape-primitive-inputs pre))
       (winner (svex-env-lookup "winner" cut))
       (slot (svex-env-lookup "slot" tape-ports))
       (read (svex-env-lookup "re" tape-ports))
       (pos (svex-env-lookup "pos" tape-ports)))
    (implies (and (bitp (car pins)) (bitp (cadr pins))
                  (equal (svex-env-lookup "done" cut) 1) (unsigned-byte-p 9 winner)
                  (true-listp tape) (< (len tape) 128) (equal slot (len tape))
                  (s03-saved-tape-matches-logical-tape-p tape prior)
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (s03-saved-tape-matches-logical-tape-p (append tape (list winner)) next)))
  :hints (("Goal"
           :expand ((:free (token saved)
                     (s03-saved-tape-matches-logical-tape-p (append tape (list token)) saved)))
           :use (s03-the-terminal-write-probes-denote-the-actual-current-and-next-saved-tape
                 (:instance s03-the-logical-terminal-tape-prefix-fits-the-ram-address-and-counter-widths
                            (token (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                            (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     (append tape (list (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                            (mv-nth 1 (s03-trained-work-edge prior pins))))))
                                     (mv-nth 0 (s03-trained-work-edge prior pins)))))
                 (:instance s03-a-written-end-position-and-framed-prefix-give-the-appended-logical-word
                            (token (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                            (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     (append tape (list (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                            (mv-nth 1 (s03-trained-work-edge prior pins))))))
                                     (mv-nth 0 (s03-trained-work-edge prior pins))))
                            (next-word (s260-physical-tape-word
                                        (s03-saved-tape-matches-logical-tape-p-witness
                                         (append tape (list (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                                (mv-nth 1 (s03-trained-work-edge prior pins))))))
                                         (mv-nth 0 (s03-trained-work-edge prior pins)))
                                        (s03-saved-physical-tape-array
                                         (mv-nth 0 (s03-trained-work-edge prior pins)))))
                            (prior-word (s260-physical-tape-word
                                         (s03-saved-tape-matches-logical-tape-p-witness
                                          (append tape (list (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                                 (mv-nth 1 (s03-trained-work-edge prior pins))))))
                                          (mv-nth 0 (s03-trained-work-edge prior pins)))
                                         (s03-saved-physical-tape-array prior))))
                 (:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     (append tape (list (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                            (mv-nth 1 (s03-trained-work-edge prior pins))))))
                                     (mv-nth 0 (s03-trained-work-edge prior pins)))))
                 (:instance stories260k-fit03-physical-done-installs-the-selected-token-and-frames-the-tape
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     (append tape (list (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                            (mv-nth 1 (s03-trained-work-edge prior pins))))))
                                     (mv-nth 0 (s03-trained-work-edge prior pins))))))
           :in-theory (union-theories '(s03-trained-work-edge (:e bitp) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
