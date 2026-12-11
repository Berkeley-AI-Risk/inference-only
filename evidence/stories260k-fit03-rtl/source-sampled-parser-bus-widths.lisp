(in-package "SV")
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defconst *s03-parser-wide-input-paths* '("winner" "pending_seed")))
(local (defconst *s03-parser-wide-input-crops*
  (list (svex-call 'concat (list 9 "winner" 0))
        (svex-call 'concat (list 128 "pending_seed" 0)))))

(local (defthmd s03-the-packed-parser-wide-ports-fit-their-declared-four-state-widths
  (s03-pre-probe-cut-p *s03-parser-wide-input-paths* *s03-parser-wide-input-paths*
                      *s03-parser-wide-input-paths* *s03-parser-wide-input-crops*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-parser-input-width-crops-evaluate-on-the-measured-words
  (equal (svexlist-eval *s03-parser-wide-input-crops*
                         (pairlis$ *s03-parser-wide-input-paths* (list winner pending)))
         (list (4vec-concat 9 winner 0) (4vec-concat 128 pending 0)))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-apply svex-env-lookup)
                           (4vec-concat 4vec-fix))))))

(local (defthmd s03-a-cropped-parser-port-word-fits-on-both-four-state-rails
  (implies (posp width)
    (let ((word (4vec-concat width value 0)))
      (and (unsigned-byte-p width (4vec->upper word))
           (unsigned-byte-p width (4vec->lower word)))))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec-p 4vec 2vec-p 2vec->val)))))

(defthmd s03-the-measured-parser-winner-and-pending-seed-ports-have-their-declared-four-state-widths
  (b* (((mv & pre &) (s03-work-edge env))
       (winner (s260-pin "winner" pre))
       (pending (s260-pin "pending_seed" pre)))
    (and (unsigned-byte-p 9 (4vec->upper winner)) (unsigned-byte-p 9 (4vec->lower winner))
         (unsigned-byte-p 128 (4vec->upper pending)) (unsigned-byte-p 128 (4vec->lower pending))))
  :hints (("Goal"
           :use (s03-the-packed-parser-wide-ports-fit-their-declared-four-state-widths
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-parser-wide-input-paths*) (inputs *s03-parser-wide-input-paths*)
                            (outputs *s03-parser-wide-input-paths*) (expressions *s03-parser-wide-input-crops*))
                 (:instance s03-the-parser-input-width-crops-evaluate-on-the-measured-words
                            (winner (s260-pin "winner" (mv-nth 1 (s03-work-edge env))))
                            (pending (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-a-cropped-parser-port-word-fits-on-both-four-state-rails
                            (width 9) (value (s260-pin "winner" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-a-cropped-parser-port-word-fits-on-both-four-state-rails
                            (width 128) (value (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(s260-pin s03-measured-paths cons-equal car-cons cdr-cons
                                        (:e posp) (:e equal) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
