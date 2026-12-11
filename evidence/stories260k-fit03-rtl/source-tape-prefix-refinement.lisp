(in-package "SV")
(include-book "source-tape-append-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun-sk s03-saved-tape-matches-logical-tape-p (tape saved)
  (forall probe
    (implies (and (natp probe) (< probe (len tape)))
      (equal (s260-physical-tape-word probe (s03-saved-physical-tape-array saved))
             (nth probe tape)))))

(defthm stories260k-fit03-an-empty-reference-tape-matches-any-physical-ram-initialization
  (s03-saved-tape-matches-logical-tape-p nil prior)
  :hints (("Goal"
           :in-theory (union-theories '(s03-saved-tape-matches-logical-tape-p (:e len) natp)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-measured-nonterminal-append-maintains-the-logical-tape-prefix-in-the-physical-ram
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (cut (s03-terminal-tape-cut-inputs pre))
       (tape-ports (s03-measured-tape-primitive-inputs pre))
       (appendp (svex-env-lookup "append_ok" cut))
       (argument (svex-env-lookup "argument" cut))
       (slot (svex-env-lookup "slot" tape-ports))
       (read (svex-env-lookup "re" tape-ports))
       (pos (svex-env-lookup "pos" tape-ports))
       (next-tape (if (equal appendp 1) (append tape (list argument)) tape)))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (true-listp tape)
                  (<= (len tape) 128)
                  (s03-saved-tape-matches-logical-tape-p tape prior)
                  (equal (svex-env-lookup "done" cut) 0)
                  (bitp appendp)
                  (implies (equal appendp 1)
                           (and (unsigned-byte-p 9 argument) (equal slot (len tape))))
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (s03-saved-tape-matches-logical-tape-p next-tape next)))
  :hints (("Goal"
           :expand ((s03-saved-tape-matches-logical-tape-p
                     tape (mv-nth 0 (s03-trained-work-edge prior pins)))
                    (s03-saved-tape-matches-logical-tape-p
                     (append tape (list (svex-env-lookup "argument" (s03-terminal-tape-cut-inputs
                                            (mv-nth 1 (s03-trained-work-edge prior pins))))))
                     (mv-nth 0 (s03-trained-work-edge prior pins))))
           :cases ((equal (svex-env-lookup "append_ok" (s03-terminal-tape-cut-inputs
                              (mv-nth 1 (s03-trained-work-edge prior pins)))) 1))
           :use ((:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness tape
                                     (mv-nth 0 (s03-trained-work-edge prior pins)))))
                 (:instance s03-saved-tape-matches-logical-tape-p-necc (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness (append tape (list (svex-env-lookup "argument"
                                            (s03-terminal-tape-cut-inputs (mv-nth 1 (s03-trained-work-edge prior pins))))))
                                     (mv-nth 0 (s03-trained-work-edge prior pins)))))
                 (:instance stories260k-fit03-a-configured-nonterminal-clock-updates-the-saved-tape-only-for-a-measured-append
                            (probe (s03-saved-tape-matches-logical-tape-p-witness tape
                                     (mv-nth 0 (s03-trained-work-edge prior pins)))))
                 (:instance stories260k-fit03-a-configured-nonterminal-clock-updates-the-saved-tape-only-for-a-measured-append
                            (probe (s03-saved-tape-matches-logical-tape-p-witness (append tape (list (svex-env-lookup "argument"
                                            (s03-terminal-tape-cut-inputs (mv-nth 1 (s03-trained-work-edge prior pins))))))
                                     (mv-nth 0 (s03-trained-work-edge prior pins))))))
           :in-theory (e/d (acl2::len-of-append acl2::nth-of-append unsigned-byte-p integer-range-p)
                           (s03-saved-tape-matches-logical-tape-p s03-trained-work-edge
                            s03-terminal-tape-cut-inputs s03-measured-tape-primitive-inputs
                            s03-saved-physical-tape-array s260-physical-tape-word svex-env-lookup))))
  :rule-classes nil)
