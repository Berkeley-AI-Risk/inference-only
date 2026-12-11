(in-package "SV")
(include-book "source-embedding-token-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-rom"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defconst *s03-embedding-token-enable* '(("core" . "token_fetch"))))
(local (defconst *s03-embedding-token-enable-expressions*
  (s260-source-control-expressions '("token_fetch") (list (cons "live" "live")))))

(local (defthmd s03-the-compiled-token-fetch-enable-is-the-measured-source-contact
  (s03-pre-probe-cut-p *s03-embedding-fetch-locals* *s03-embedding-fetch-inputs*
                       *s03-embedding-token-enable* *s03-embedding-token-enable-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-pc-one-token-fetch-is-selected-only-on-its-live-first-clock
  (implies (and (unsigned-byte-p 7 age) (bitp live))
    (equal (svexlist-eval *s03-embedding-token-enable-expressions*
                         (pairlis$ *s03-embedding-fetch-locals* (list 1 age live)))
           (list (if (and (equal age 0) (equal live 1)) 1 0))))
  :rule-classes nil))

(defthm stories260k-fit03-the-live-embedding-entry-clock-captures-the-saved-token-and-frames-it-after-entry
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (word (car (s03-saved-scalar-words (equal age 0) prior))))
    (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 10 word)
                  (equal (s03-measured-paths *s03-embedding-fetch-inputs* pre) (list 1 age 1)))
      (equal (car (s03-saved-scalar-words nil next)) word)))
  :hints (("Goal"
           :use (s03-the-compiled-token-fetch-enable-is-the-measured-source-contact
                 stories260k-fit03-the-actual-embedding-token-fetch-latches-the-retired-token-and-later-clocks-hold-it
                 (:instance s03-pc-one-token-fetch-is-selected-only-on-its-live-first-clock (live 1))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-embedding-fetch-locals*) (inputs *s03-embedding-fetch-inputs*)
                            (outputs *s03-embedding-token-enable*) (expressions *s03-embedding-token-enable-expressions*)))
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) (:e bitp)
                                        (:e equal) (:e <) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-two-measured-embedding-clocks-deliver-the-retired-tape-token-to-the-trained-rom-read
  (b* (((mv after-fetch fetch &) (s03-trained-work-edge prior fetch-pin))
       ((mv & read post) (s03-trained-work-edge after-fetch read-pin))
       (token (car (s03-saved-scalar-words t prior))))
    (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane)
                  (equal (s03-measured-paths *s03-embedding-fetch-inputs* fetch) '(1 0 1))
                  (equal (s03-measured-paths *s03-embedding-fetch-inputs* read) '(1 1 1))
                  (equal (s03-head-contact "ii" read) lane))
      (and (equal (s03-head-contact "token_operand" read) token)
           (equal (s03-head-contact "weight_q" post)
                  (loghead 10 (acl2::tp-read (list :rom :emb 0 token lane) ram (acl2::stories260k-fixed-rom) tape))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-live-embedding-entry-clock-captures-the-saved-token-and-frames-it-after-entry
                            (age 0) (common (s260-source-configuration)) (pins fetch-pin))
                 (:instance s03-the-measured-token-and-embedding-operand-are-the-actual-saved-scalar-words
                            (common (s260-source-configuration)) (pins read-pin)
                            (prior (mv-nth 0 (s03-trained-work-edge prior fetch-pin))))
                 (:instance stories260k-fit03-the-actual-embedding-weight-read-latches-the-trained-token-row-and-activation-lane
                            (prior (mv-nth 0 (s03-trained-work-edge prior fetch-pin))) (pins read-pin)
                            (token (car (s03-saved-scalar-words t prior)))))
           :in-theory (union-theories '(s03-trained-work-edge unsigned-byte-p integer-range-p
                                        (:e expt) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
