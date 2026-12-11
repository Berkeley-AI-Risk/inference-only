(in-package "SV")
(include-book "source-pre-head-rotary-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-rotary-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-rotary-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthm s03-the-rotary-port-list-starts-with-the-actual-clock-inputs
  (equal *s03-rotary-port-low-equations*
         (append *s03-rotary-clock-input-equations* (s03-work-low-equations '(("core" . "sin_q")))))
  :hints (("Goal"
           :in-theory (union-theories '((:e append) (:e s03-work-low-equations)) (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthm s03-the-bypass-operand-is-the-third-rotary-clock-input
  (equal (caddr *s03-rotary-clock-input-equations*)
         (car (s03-work-low-equations *s03-rotary-clock-output-paths*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-work-low-equations) (:e car) (:e cdr)) (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-a-rotary-site-is-before-the-logit-head
  (implies (s03-rotary-site-operand pc) (< pc 98))
  :hints (("Goal" :in-theory (enable s03-rotary-site-operand)))))

(local (defthmd s03-a-running-rotary-cursor-has-defined-physical-coordinate-words
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 i) (natp i) (unsigned-byte-p 7 pos)
         (integer-listp (list pc age 1 i pos))))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp integer-listp nth car-cons cdr-cons eql
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reached-rotary-input-ports-are-the-measured-cursor-and-live-word
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 pc age i j k ell pos limit))
                (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))
    (and (equal (s03-measured-paths *s03-rotary-control-input-paths* pre) (list pc age 1 i pos))
         (equal (s03-measured-paths *s03-rotary-decode-input-paths* pre)
                (list pc age 1 i pos (s03-head-contact "rotary_data" pre)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defconst *s03-rotary-control-word-slices*
  '(("pc" concat 8 "pc" 0) ("age" concat 7 "age" 0) ("live" . 1)
    ("ii" concat 10 "ii" 0) ("pos" concat 7 "pos" 0) ("rotary_data" . "rotary_data"))))

(local (defconst *s03-bounded-rotary-control-forms*
  (svexlist-rewrite-top
    (svexlist-subst (take 2 *s03-rotary-port-expressions*) *s03-rotary-control-word-slices*))))

(local (defthmd s03-a-natural-rotary-control-word-is-unchanged-by-its-width-slice
  (implies (and (posp width) (unsigned-byte-p width word))
    (equal (4vec-concat width word 0) word))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              acl2::loghead-identity)))))

(local (defthmd s03-slicing-the-rotary-control-words-preserves-the-in-range-bindings
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 lane)
                (unsigned-byte-p 7 position) (4vec-p word))
    (let ((bindings (pairlis$ *s03-rotary-decode-inputs* (list pc age 1 lane position word))))
      (equal (svex-alist-eval *s03-rotary-control-word-slices* bindings) bindings)))
  :hints (("Goal"
           :in-theory (union-theories '(svex-alist-eval pairlis$ svex-eval-of-quoted svexlist-eval-of-cons
                                        svexlist-eval-nil svex-apply 4veclist-nth-safe 4veclist-fix nth
                                        svex-env-fastlookup svex-env-lookup-of-cons-split
                                        4vec-fix-of-4vec 4vec-p-when-integerp
                                        s03-a-natural-rotary-control-word-is-unchanged-by-its-width-slice
                                        unsigned-byte-p integer-range-p posp
                                        cons-equal car-cons cdr-cons (:e equal) (:e svar-fix) (:e svar-p)
                                        (:e svex-kind) (:e svex-quote->val) (:e svex-var->name)
                                        (:e svex-call->args) (:e svex-call->fn) (:e fnsym-fix)
                                        (:e consp) (:e endp) (:e atom) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (fgl::def-fgl-thm s03-the-bounded-rotary-control-forms-denote-the-reference-address-and-fetch-age
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 lane)
                (unsigned-byte-p 7 position) (s03-rotary-site-operand pc))
    (equal (svexlist-eval *s03-bounded-rotary-control-forms*
             (pairlis$ *s03-rotary-decode-inputs* (list pc age 1 lane position word)))
           (list (if (equal age 0) 1 0) (ash (s03-rotary-word-address pc lane position) 4))))
  :rule-classes nil))

(local (defthmd s03-the-rotary-svex-control-forms-denote-the-reference-address-and-fetch-age
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 lane)
                (unsigned-byte-p 7 position) (s03-rotary-site-operand pc) (4vec-p word))
    (equal (svexlist-eval (take 2 *s03-rotary-port-expressions*)
                         (pairlis$ *s03-rotary-decode-inputs* (list pc age 1 lane position word)))
           (list (if (equal age 0) 1 0) (ash (s03-rotary-word-address pc lane position) 4))))
  :hints (("Goal"
           :use (s03-slicing-the-rotary-control-words-preserves-the-in-range-bindings
                 s03-the-bounded-rotary-control-forms-denote-the-reference-address-and-fetch-age
                 (:instance svexlist-rewrite-top-correct
                            (x (svexlist-subst (take 2 *s03-rotary-port-expressions*) *s03-rotary-control-word-slices*))
                            (verbosep nil)
                            (env (pairlis$ *s03-rotary-decode-inputs* (list pc age 1 lane position word))))
                 (:instance svexlist-eval-of-svexlist-subst
                            (pat (take 2 *s03-rotary-port-expressions*))
                            (al *s03-rotary-control-word-slices*)
                            (env (pairlis$ *s03-rotary-decode-inputs* (list pc age 1 lane position word)))))
           :in-theory (union-theories '((:e svexlist-rewrite-top) (:e svexlist-subst) (:e take))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-two-rotary-bypass-operand-roots-agree-at-the-physical-low-edge
  (equal (s03-measured-paths '(("core" . "sin_q")) (mv-nth 1 (s03-work-edge env)))
         (s03-measured-paths '(("core" . "cos_q")) (mv-nth 1 (s03-work-edge env))))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '(("core" . "sin_q"))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '(("core" . "cos_q")))))
           :in-theory (union-theories '((:e s03-work-low-equations) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-a-released-rotary-clock-uses-the-reached-tensor-address-and-holds-after-fetch
  (b* ((env (s03-source-edge-environment prior pin common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (address (s03-rotary-word-address pc i pos))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-rotary-site-operand pc) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (svexlist-eval *s03-rotary-clock-input-equations* env)
                  (list (if (equal age 0) 1 0) (ash address 4) (s03-head-contact "cos_q" pre)))
           (equal (s03-head-contact "sin_q" pre) (s03-head-contact "cos_q" pre))
           (unsigned-byte-p 10 address)
           (equal (s260-address-from-pins :rotary address) (s03-rotary-reference-key pc i pos)))))
  :hints (("Goal"
           :use (s03-a-rotary-site-is-before-the-logit-head
                 s03-a-running-rotary-cursor-has-defined-physical-coordinate-words
                 (:instance s03-a-reached-rotary-coordinate-selects-the-same-reference-key-through-the-physical-address
                            (lane i) (position pos))
                 (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin))
                 s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                 (:instance s03-the-reached-rotary-input-ports-are-the-measured-cursor-and-live-word
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-the-rotary-svex-control-forms-denote-the-reference-address-and-fetch-age
                            (lane i) (position pos)
                            (word (s03-head-contact "rotary_data" (mv-nth 1 (s03-work-edge
                                    (s03-source-edge-environment prior pin common))))))
                 (:instance s03-the-actual-rotary-enable-address-and-bypass-decode-follow-the-measured-core
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance s03-the-low-rotary-equations-observe-the-actual-source-ports
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance s03-the-two-rotary-bypass-operand-roots-agree-at-the-physical-low-edge
                            (env (s03-source-edge-environment prior pin common)))
                 s03-the-rotary-port-list-starts-with-the-actual-clock-inputs
                 s03-the-bypass-operand-is-the-third-rotary-clock-input
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (env (s03-source-edge-environment prior pin common)) (paths *s03-rotary-clock-output-paths*)))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths 4vec-p-of-svex-env-lookup svexlist-eval-of-append
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        car-cons cdr-cons cons-equal (:e take) (:e svar)
                                        (:e s03-work-low-equations) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
