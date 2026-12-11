(in-package "SV")
(include-book "source-tape-word-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-terminal-tape-cut-keys* '("append_ok" "done" "winner" "argument"))
(defconst *s03-terminal-tape-cut-paths* '(("tape_ram" . "CEA") "tape_write_data"))
(defconst *s03-terminal-tape-cut-expressions*
  (list (svex-call 'concat (list 1 (car *s03-tape-write-spec*) 0))
        (svex-call 'concat (list 9 (caddr *s03-tape-write-spec*) 0))))

(local (defthmd s03-terminal-tape-cut-is-the-actual-source-write-mux
  (s03-pre-probe-cut-p *s03-terminal-tape-cut-keys* *s03-terminal-tape-cut-keys*
                       *s03-terminal-tape-cut-paths* *s03-terminal-tape-cut-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-source-tape-write-mux-denotes-the-measured-inputs
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths *s03-terminal-tape-cut-paths* pre)
           (svexlist-eval *s03-terminal-tape-cut-expressions*
             (pairlis$ *s03-terminal-tape-cut-keys* (s03-measured-paths *s03-terminal-tape-cut-keys* pre)))))
  :hints (("Goal"
           :use (s03-terminal-tape-cut-is-the-actual-source-write-mux
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-terminal-tape-cut-keys*) (inputs *s03-terminal-tape-cut-keys*)
                            (outputs *s03-terminal-tape-cut-paths*) (expressions *s03-terminal-tape-cut-expressions*)))
           :in-theory (theory 'minimal-theory)))))

(defund s03-terminal-tape-cut-inputs (pre)
  (pairlis$ *s03-terminal-tape-cut-keys* (s03-measured-paths *s03-terminal-tape-cut-keys* pre)))

(local (defthmd s03-one-bit-mask-is-zero-or-one
  (or (equal (loghead 1 word) 0) (equal (loghead 1 word) 1))
  :hints (("Goal"
           :use ((:instance bitops::unsigned-byte-p-of-loghead (bitops::i word) (bitops::size 1) (bitops::size1 1)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (loghead))))))

(local (defthmd s03-done-overrides-an-unknown-append-enable
  (and (equal (logior 1 (logand (loghead 1 upper) (loghead 1 lower))) 1)
       (equal (logior 1 (loghead 1 upper) (loghead 1 lower)) 1)
       (equal (logior 1 (loghead 1 upper)) 1))
  :hints (("Goal"
           :use ((:instance s03-one-bit-mask-is-zero-or-one (word upper))
                 (:instance s03-one-bit-mask-is-zero-or-one (word lower)))
           :in-theory (union-theories '((:e binary-logior) (:e binary-logand)) (theory 'minimal-theory))))))

(local (defthmd s03-terminal-done-forces-write-of-the-selected-token
  (let ((token (svex-env-lookup "winner" inputs)))
    (implies (and (equal (svex-env-lookup "done" inputs) 1) (unsigned-byte-p 9 token))
      (equal (svexlist-eval *s03-terminal-tape-cut-expressions* inputs) (list 1 token))))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-kind svex-quote->val svex-var->name
                            svex-call->fn svex-call->args svex-apply 4vec-bitor 4vec-concat 4vec-?
                            3vec-bitor 3vec-? 3vec-fix 3vec-p 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                            s03-done-overrides-an-unknown-append-enable)
                           (loghead unsigned-byte-p integer-range-p))))))

(defthmd s03-source-done-writes-the-measured-winner-to-the-tape-port
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (inputs (s03-terminal-tape-cut-inputs pre))
         (winner (svex-env-lookup "winner" inputs)))
    (implies (and (equal (svex-env-lookup "done" inputs) 1) (unsigned-byte-p 9 winner))
      (equal (s03-measured-paths *s03-terminal-tape-cut-paths* pre) (list 1 winner))))
  :hints (("Goal"
           :use (s03-source-tape-write-mux-denotes-the-measured-inputs
                 (:instance s03-terminal-done-forces-write-of-the-selected-token
                            (inputs (s03-terminal-tape-cut-inputs (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(s03-terminal-tape-cut-inputs) (theory 'minimal-theory)))))

(local (defthmd s03-the-two-write-probes-bind-the-primitive-enable-and-data
  (implies (equal (s03-measured-paths *s03-terminal-tape-cut-paths* pre) (list 1 winner))
    (and (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre)) 1)
         (equal (svex-env-lookup "d" (s03-measured-tape-primitive-inputs pre)) (4vec-fix winner))))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-measured-tape-primitive-inputs svex-env-lookup svex-env-fix)))))

(local (defthmd s03-terminal-defined-token-needs-no-tape-crop
  (implies (unsigned-byte-p 9 winner)
    (equal (4vec-concat 9 (4vec-fix winner) 0) winner))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-fix 4vec->upper 4vec->lower)))))

(defthm stories260k-fit03-physical-done-installs-the-selected-token-and-frames-the-tape
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       (cut (s03-terminal-tape-cut-inputs pre))
       (tape (s03-measured-tape-primitive-inputs pre))
       (winner (svex-env-lookup "winner" cut))
       (slot (svex-env-lookup "slot" tape))
       (read (svex-env-lookup "re" tape))
       (pos (svex-env-lookup "pos" tape)))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (equal (svex-env-lookup "done" cut) 1) (unsigned-byte-p 9 winner)
                  (unsigned-byte-p 8 slot) (bitp read)
                  (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
             (if (equal probe slot) winner (s260-physical-tape-word probe (svex-env-lookup "ram" tape))))))
  :hints (("Goal"
           :use (stories260k-fit03-configured-source-tape-reads-and-updates-exactly-the-addressed-words
                 (:instance s03-source-done-writes-the-measured-winner-to-the-tape-port
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-two-write-probes-bind-the-primitive-enable-and-data
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (winner (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                                              (mv-nth 1 (s03-trained-work-edge prior pins))))))
                 (:instance s03-terminal-defined-token-needs-no-tape-crop
                            (winner (svex-env-lookup "winner" (s03-terminal-tape-cut-inputs
                                                              (mv-nth 1 (s03-trained-work-edge prior pins)))))))
           :in-theory (union-theories '(s03-trained-work-edge (:e bitp)) (theory 'minimal-theory))))
  :rule-classes nil)
