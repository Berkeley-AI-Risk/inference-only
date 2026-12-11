(in-package "SV")
(include-book "source-terminal-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defconst *s03-tape-record-inputs* '("length" "tape_write_data"))
(defconst *s03-tape-record-probes* '(("tape_ram" . "ADA") ("tape_ram" . "DI")))
(defconst *s03-tape-record-expressions* (list (cadr *s03-tape-write-spec*) "tape_write_data"))

(local (defthmd s03-the-tape-record-address-and-data-come-from-the-physical-ports
  (s03-pre-probe-cut-p *s03-tape-record-inputs* *s03-tape-record-inputs*
                       *s03-tape-record-probes* *s03-tape-record-expressions*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-tape-record-address-is-the-length-padded-with-three-zero-bits
  (implies (and (unsigned-byte-p 8 length) (unsigned-byte-p 9 token))
    (equal (svexlist-eval *s03-tape-record-expressions*
                         (list (cons "length" length) (cons "tape_write_data" token)))
           (list (ash length 3) token)))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-kind svex-quote->val svex-var->name
                            svex-call->fn svex-call->args svex-apply 4vec-concat 4vec
                            4vec->upper 4vec->lower 2vec-p 2vec->val acl2::loghead-identity
                            svex-env-lookup-of-cons-split 4vec-fix)
                           (unsigned-byte-p integer-range-p loghead ash))))))

(local (defthmd s03-typed-tape-write-ports-produce-the-logical-tape-row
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

(defthmd s03-the-actual-tape-write-record-on-done-has-the-current-length-and-winner
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (equal (s260-pin "done" pre) 1)
                  (equal (s260-pin "winner" pre) token) (unsigned-byte-p 9 token)
                  (equal (s260-pin "length" pre) length) (unsigned-byte-p 8 length))
      (equal (s260-tape-row t pre post) (list (list :tape (list :tape length) token)))))
  :hints (("Goal"
           :use (s03-the-tape-record-address-and-data-come-from-the-physical-ports
                 s03-the-tape-record-address-is-the-length-padded-with-three-zero-bits
                 s03-source-done-writes-the-measured-winner-to-the-tape-port
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-tape-record-inputs*) (inputs *s03-tape-record-inputs*)
                            (outputs *s03-tape-record-probes*) (expressions *s03-tape-record-expressions*))
                 (:instance s03-typed-tape-write-ports-produce-the-logical-tape-row
                            (pre (mv-nth 1 (s03-work-edge env)))
                            (post (mv-nth 2 (s03-work-edge env)))))
           :in-theory (e/d (s03-terminal-tape-cut-inputs s03-measured-paths s260-pin
                            svex-env-lookup-of-cons-split pairlis$ cons-equal)
                           (svex-env-lookup svexlist-eval s260-tape-row unsigned-byte-p s03-work-edge))
           :do-not-induct t)))
