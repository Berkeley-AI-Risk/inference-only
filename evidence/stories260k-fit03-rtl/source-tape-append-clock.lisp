(in-package "SV")
(include-book "source-terminal-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-saved-tape-array-path* '(("tape_ram" . "ram_MEM")))

(defund s03-saved-physical-tape-array (saved)
  (car (svexlist-eval (s03-work-low-equations *s03-saved-tape-array-path*) saved)))

(local (defthmd s03-the-tape-array-observation-is-a-compiled-delay-projection
  (s03-contact-saved-state-check-p *s03-saved-tape-array-path*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-tape-mux-cut-denotes-the-real-measured-write-enable-and-word
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths *s03-terminal-tape-cut-paths* pre)
           (svexlist-eval *s03-terminal-tape-cut-expressions* (s03-terminal-tape-cut-inputs pre))))
  :hints (("Goal"
           :use ((:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-terminal-tape-cut-keys*) (inputs *s03-terminal-tape-cut-keys*)
                            (outputs *s03-terminal-tape-cut-paths*) (expressions *s03-terminal-tape-cut-expressions*)))
           :in-theory (union-theories '(s03-terminal-tape-cut-inputs (:e s03-pre-probe-cut-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-append-controls-the-tape-mux-independently-of-the-uncommitted-winner
  (let ((appendp (svex-env-lookup "append_ok" inputs))
        (argument (svex-env-lookup "argument" inputs)))
    (implies (and (equal (svex-env-lookup "done" inputs) 0) (bitp appendp))
      (and (equal (car (svexlist-eval *s03-terminal-tape-cut-expressions* inputs)) appendp)
           (implies (unsigned-byte-p 9 argument)
             (equal (cadr (svexlist-eval *s03-terminal-tape-cut-expressions* inputs)) argument)))))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-kind svex-quote->val svex-var->name
                            svex-call->fn svex-call->args svex-apply 4vec-bitor 4vec-concat 4vec-?
                            3vec-bitor 3vec-? 3vec-fix 3vec-p 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val bitp)
                           (loghead unsigned-byte-p integer-range-p))))))

(local (defthmd s03-measured-tape-array-and-write-ports-are-the-exact-primitive-inputs-and-state-outputs
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (tape (s03-measured-tape-primitive-inputs pre)))
    (and (equal (svex-env-lookup "we" tape) (car (s03-measured-paths *s03-terminal-tape-cut-paths* pre)))
         (equal (svex-env-lookup "d" tape) (cadr (s03-measured-paths *s03-terminal-tape-cut-paths* pre)))
         (equal (svex-env-lookup "ram" tape) (s03-saved-physical-tape-array prior))
         (equal (car (s03-measured-paths *s03-tape-next-ports* post)) (s03-saved-physical-tape-array next))))
  :hints (("Goal"
           :use (s03-the-tape-array-observation-is-a-compiled-delay-projection
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-array-path*)))
           :in-theory (e/d (s03-measured-tape-primitive-inputs s03-measured-paths s03-saved-physical-tape-array
                            svex-env-lookup-of-cons-split pairlis$)
                           (svex-env-lookup svexlist-eval s03-work-edge s03-source-edge-environment
                            s03-work-low-equations))))))

(local (defthmd s03-a-defined-append-token-needs-no-tape-crop
  (implies (unsigned-byte-p 9 token)
    (equal (4vec-concat 9 token 0) token))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower)))))

(defthm stories260k-fit03-a-configured-nonterminal-clock-updates-the-saved-tape-only-for-a-measured-append
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (cut (s03-terminal-tape-cut-inputs pre))
       (tape (s03-measured-tape-primitive-inputs pre))
       (appendp (svex-env-lookup "append_ok" cut))
       (argument (svex-env-lookup "argument" cut))
       (slot (svex-env-lookup "slot" tape))
       (read (svex-env-lookup "re" tape))
       (pos (svex-env-lookup "pos" tape)))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (equal (svex-env-lookup "done" cut) 0) (bitp appendp)
                  (implies (equal appendp 1) (and (unsigned-byte-p 9 argument) (unsigned-byte-p 8 slot)))
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (equal (s260-physical-tape-word probe (s03-saved-physical-tape-array next))
             (if (and (equal appendp 1) (equal probe slot)) argument
               (s260-physical-tape-word probe (s03-saved-physical-tape-array prior))))))
  :hints (("Goal"
           :use (stories260k-fit03-configured-source-tape-reads-and-updates-exactly-the-addressed-words
                 (:instance s03-the-tape-mux-cut-denotes-the-real-measured-write-enable-and-word
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-append-controls-the-tape-mux-independently-of-the-uncommitted-winner
                            (inputs (s03-terminal-tape-cut-inputs (mv-nth 1 (s03-trained-work-edge prior pins)))))
                 (:instance s03-a-defined-append-token-needs-no-tape-crop
                            (token (svex-env-lookup "argument"
                                                    (s03-terminal-tape-cut-inputs (mv-nth 1 (s03-trained-work-edge prior pins))))))
                 (:instance s03-measured-tape-array-and-write-ports-are-the-exact-primitive-inputs-and-state-outputs
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge (:e bitp)) (theory 'minimal-theory))))
  :rule-classes nil)
