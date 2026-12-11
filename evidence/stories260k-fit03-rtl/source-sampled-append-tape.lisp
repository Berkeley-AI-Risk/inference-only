(in-package "SV")
(include-book "source-tape-prefix-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(local (defthmd s03-the-three-append-record-probes-evaluate-the-exact-tape-write-cut
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths *s03-tape-write-pins* pre)
           (svexlist-eval *s03-tape-write-spec*
             (pairlis$ *s03-tape-write-inputs* (s03-measured-paths *s03-tape-write-inputs* pre)))))
  :hints (("Goal"
           :use ((:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-tape-write-inputs*) (inputs *s03-tape-write-inputs*)
                            (outputs *s03-tape-write-pins*) (expressions *s03-tape-write-spec*)))
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-a-measured-append-writes-the-physical-slot-and-nine-bit-argument
  (implies (and (unsigned-byte-p 8 length) (unsigned-byte-p 9 token))
    (equal (svexlist-eval *s03-tape-write-spec*
             (list (cons "append_ok" 1) (cons "done" 0) (cons "length" length)
                   (cons "winner" winner) (cons "argument" token)))
           (list 1 (ash length 3) token)))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-kind svex-quote->val svex-var->name
                            svex-call->fn svex-call->args svex-apply 4vec-bitor 3vec-bitor
                            4vec-? 3vec-? 3vec-fix 3vec-p 4vec-concat 4vec->upper 4vec->lower
                            4vec 2vec-p 2vec->val acl2::loghead-identity
                            svex-env-lookup-of-cons-split 4vec-fix)
                           (unsigned-byte-p integer-range-p loghead ash))))))

(local (defthmd s03-pairing-the-five-tape-cut-pins-binds-their-physical-names
  (equal (pairlis$ *s03-tape-write-inputs* (list appendp done length winner token))
         (list (cons "append_ok" appendp) (cons "done" done) (cons "length" length)
               (cons "winner" winner) (cons "argument" token)))
  :hints (("Goal" :in-theory (enable pairlis$)))))

(local (defthmd s03-the-five-tape-mux-inputs-are-the-physical-command-and-data-pins
  (equal (s03-measured-paths *s03-tape-write-inputs* pre)
         (list (s260-pin "append_ok" pre) (s260-pin "done" pre) (s260-pin "length" pre)
               (s260-pin "winner" pre) (s260-pin "argument" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-append-ports-decode-to-one-ordered-logical-tape-write-row
  (implies (and (equal (s03-measured-paths *s03-tape-write-pins* pre)
                       (list 1 (ash length 3) token))
                (unsigned-byte-p 8 length) (unsigned-byte-p 9 token))
    (equal (s260-tape-row t pre post) (list (list :tape (list :tape length) token))))
  :hints (("Goal"
           :use ((:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 9) (raw token)))
           :in-theory (e/d (s03-measured-paths s260-tape-row s260-observed-lane s260-address-from-pins
                            s260-pin cons-equal bitops::logtail-of-ash)
                           (svex-env-lookup s260-pin-word unsigned-byte-p))
           :do-not-induct t))))

(defthmd s03-the-physical-append-observer-emits-one-tape-row-at-the-current-length
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (equal (s260-pin "append_ok" pre) 1) (equal (s260-pin "done" pre) 0)
                  (equal (s260-pin "argument" pre) token) (unsigned-byte-p 9 token)
                  (equal (s260-pin "length" pre) length) (unsigned-byte-p 8 length))
      (equal (s260-tape-row t pre post) (list (list :tape (list :tape length) token)))))
  :hints (("Goal"
           :use (s03-the-three-append-record-probes-evaluate-the-exact-tape-write-cut
                 (:instance s03-pairing-the-five-tape-cut-pins-binds-their-physical-names
                            (appendp 1) (done 0)
                            (winner (s260-pin "winner" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-a-measured-append-writes-the-physical-slot-and-nine-bit-argument
                            (winner (s260-pin "winner" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-the-five-tape-mux-inputs-are-the-physical-command-and-data-pins
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-append-ports-decode-to-one-ordered-logical-tape-write-row
                            (pre (mv-nth 1 (s03-work-edge env))) (post (mv-nth 2 (s03-work-edge env)))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-append-memory-cut-uses-the-physical-command-and-tape-address-pins
  (and (equal (svex-env-lookup "append_ok" (s03-terminal-tape-cut-inputs pre)) (s260-pin "append_ok" pre))
       (equal (svex-env-lookup "done" (s03-terminal-tape-cut-inputs pre)) (s260-pin "done" pre))
       (equal (svex-env-lookup "argument" (s03-terminal-tape-cut-inputs pre)) (s260-pin "argument" pre))
       (equal (svex-env-lookup "slot" (s03-measured-tape-primitive-inputs pre)) (s260-pin "length" pre))
       (equal (svex-env-lookup "re" (s03-measured-tape-primitive-inputs pre)) (s260-pin '("tape_ram" . "CEB") pre)))
  :hints (("Goal"
           :in-theory (enable s03-terminal-tape-cut-inputs s03-measured-tape-primitive-inputs
                              s03-measured-paths s260-pin svex-env-lookup svex-env-fix)))))

(local (defthmd s03-a-parked-source-clock-disables-the-actual-tape-read
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
      (equal (s260-pin '("tape_ram" . "CEB") pre) 0)))
  :hints (("Goal"
           :use (s03-all-ordinary-work-enables-are-zero-on-a-physically-parked-core-clock
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-parked-core-observed-gate-paths*) (sample (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("tape_ram" . "CEB")) (paths *s03-parked-core-observed-gate-paths*)
                            (sample (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s260-binding-agrees-p car-cons cdr-cons
                                        (:e member-equal) (:e equal) (:e endp) (:e svar-p)
                                        (:e repeat) (:e len))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-parked-physical-append-keeps-the-logical-tape-prefix-and-appends-the-measured-token
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (equal (car pins) 1) (bitp (cadr pins))
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (s260-pin "append_ok" pre) 1) (equal (s260-pin "done" pre) 0)
                  (equal (s260-pin "argument" pre) token) (unsigned-byte-p 9 token)
                  (equal (s260-pin "length" pre) (len tape)) (<= (len tape) 128)
                  (true-listp tape) (s03-saved-tape-matches-logical-tape-p tape prior))
      (s03-saved-tape-matches-logical-tape-p (append tape (list token)) next)))
  :hints (("Goal"
           :use (stories260k-fit03-a-measured-nonterminal-append-maintains-the-logical-tape-prefix-in-the-physical-ram
                 (:instance s03-a-parked-source-clock-disables-the-actual-tape-read
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-append-memory-cut-uses-the-physical-command-and-tape-address-pins
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-trained-work-edge (:e equal) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
