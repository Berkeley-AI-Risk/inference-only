(in-package "SV")
(include-book "source-tape-terminal-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-the-measured-capacity-commit-token (prior pins)
  (b* (((mv & pre &) (s03-trained-work-edge prior pins)))
    (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs pre))))

(local (defthmd s03-the-terminal-write-observer-reads-the-actual-before-and-after-tape-arrays
  (b* (((mv next pre post) (s03-trained-work-edge prior pins)))
    (and (equal (svex-env-lookup "ram" (s03-measured-tape-primitive-inputs pre))
                (s03-saved-physical-tape-array prior))
         (equal (car (s03-measured-paths *s03-tape-next-ports* post))
                (s03-saved-physical-tape-array next))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-array-path*) (common (s260-source-configuration))))
           :in-theory (e/d (s03-trained-work-edge s03-measured-tape-primitive-inputs
                            s03-measured-paths s03-saved-physical-tape-array svex-env-lookup-of-cons-split
                            pairlis$ (:e s03-contact-saved-state-check-p))
                           (svex-env-lookup svexlist-eval s03-work-edge s03-source-edge-environment
                            s03-work-low-equations))))))

(local (defthmd s03-a-tape-at-capacity-and-its-terminal-write-fit-the-physical-addresses
  (implies (and (<= (len tape) 128) (natp probe) (< probe (len (append tape (list token)))))
    (and (unsigned-byte-p 8 (len tape)) (unsigned-byte-p 11 probe)))
  :hints (("Goal" :in-theory (enable acl2::len-of-append unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-terminal-word-and-unchanged-prefix-denote-the-reference-tape-extension
  (b* ((extended (append tape (list token)))
       (probe (s03-saved-tape-matches-logical-tape-p-witness extended next))
       (next-word (s260-physical-tape-word probe (s03-saved-physical-tape-array next)))
       (prior-word (s260-physical-tape-word probe (s03-saved-physical-tape-array prior))))
    (implies (and (s03-saved-tape-matches-logical-tape-p tape prior)
                  (implies (and (natp probe) (< probe (len extended)))
                    (equal next-word (if (equal probe (len tape)) token prior-word))))
      (s03-saved-tape-matches-logical-tape-p extended next)))
  :hints (("Goal"
           :expand ((s03-saved-tape-matches-logical-tape-p (append tape (list token)) next))
           :use ((:instance s03-saved-tape-matches-logical-tape-p-necc
                            (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness (append tape (list token)) next))))
           :in-theory (e/d (acl2::len-of-append acl2::nth-of-append)
                           (s03-saved-physical-tape-array s260-physical-tape-word))
           :do-not-induct t))))

(defthm stories260k-fit03-a-physical-sample-commit-extends-the-reference-tape-even-at-the-128-token-context-capacity
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (cut (s03-terminal-tape-cut-inputs pre))
       (ports (s03-measured-tape-primitive-inputs pre))
       (winner (s03-the-measured-capacity-commit-token prior pins))
       (read (svex-env-lookup "re" ports)))
    (implies (and (bitp (car pins)) (bitp (cadr pins))
                  (equal (svex-env-lookup "done" cut) 1) (unsigned-byte-p 9 winner)
                  (true-listp tape) (<= (len tape) 128)
                  (equal (svex-env-lookup "slot" ports) (len tape))
                  (s03-saved-tape-matches-logical-tape-p tape prior)
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 (svex-env-lookup "pos" ports))))
      (s03-saved-tape-matches-logical-tape-p (append tape (list winner)) next)))
  :hints (("Goal"
           :use (s03-the-terminal-write-observer-reads-the-actual-before-and-after-tape-arrays
                 (:instance s03-the-terminal-word-and-unchanged-prefix-denote-the-reference-tape-extension
                            (token (s03-the-measured-capacity-commit-token prior pins))
                            (next (mv-nth 0 (s03-trained-work-edge prior pins))))
                 (:instance s03-a-tape-at-capacity-and-its-terminal-write-fit-the-physical-addresses
                            (token (s03-the-measured-capacity-commit-token prior pins))
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     (append tape (list (s03-the-measured-capacity-commit-token prior pins)))
                                     (mv-nth 0 (s03-trained-work-edge prior pins)))))
                 (:instance stories260k-fit03-physical-done-installs-the-selected-token-and-frames-the-tape
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     (append tape (list (s03-the-measured-capacity-commit-token prior pins)))
                                     (mv-nth 0 (s03-trained-work-edge prior pins))))))
           :in-theory (union-theories '(s03-the-measured-capacity-commit-token s03-trained-work-edge
                                        car-cons cdr-cons (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
