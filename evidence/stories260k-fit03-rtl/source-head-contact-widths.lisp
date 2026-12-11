(in-package "SV")
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-head-contact-widths*
  '(("live" 1) ("slow" 1) ("final_age" 1) ("start" 1) ("ell" 10) ("last_q" 10) ("pos" 10)))
(defconst *s03-head-width-keys* (strip-cars *s03-head-contact-widths*))
(defconst *s03-head-width-paths* (s260-child-paths '("core") *s03-head-width-keys*))
(defconst *s03-head-width-expressions*
  (s03-sampler-storage-expressions *s03-head-contact-widths* *s03-head-width-keys*))

(local (defthmd s03-head-probe-width-crops-pass-the-four-state-check
  (s03-pre-probe-cut-p *s03-head-width-keys* *s03-head-width-paths*
                       *s03-head-width-paths* *s03-head-width-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-head-width-crop-limits-both-logic-components
  (implies (posp width)
    (let ((value (4vec-concat width word 0)))
      (and (4vec-p value)
           (unsigned-byte-p width (4vec->upper value))
           (unsigned-byte-p width (4vec->lower value)))))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec-p 4vec 2vec-p 2vec->val)))))

(local (defthmd s03-evaluating-cropped-contacts-preserves-the-declared-widths
  (implies (s03-positive-width-declarations-p fields)
    (s03-four-state-words-fit-the-declared-widths-p fields
      (svexlist-eval (s03-sampler-storage-expressions fields expressions) env)))
  :hints (("Goal" :induct (s03-sampler-storage-expressions fields expressions)
           :in-theory (e/d (svex-eval svex-kind svex-quote->val svex-call->fn svex-call->args svex-apply
                            svexlist-eval s03-head-width-crop-limits-both-logic-components)
                           (4vec-concat 4vec->upper 4vec->lower unsigned-byte-p integer-range-p))))))

(defthm stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
  (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
    (s03-measured-paths *s03-head-width-paths* (mv-nth 1 (s03-work-edge env))))
  :hints (("Goal"
           :use (s03-head-probe-width-crops-pass-the-four-state-check
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-head-width-keys*) (inputs *s03-head-width-paths*)
                            (outputs *s03-head-width-paths*) (expressions *s03-head-width-expressions*))
                 (:instance s03-evaluating-cropped-contacts-preserves-the-declared-widths
                            (fields *s03-head-contact-widths*) (expressions *s03-head-width-keys*)
                            (env (pairlis$ *s03-head-width-keys*
                                          (s03-measured-paths *s03-head-width-paths* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '((:e s03-positive-width-declarations-p) (:e s03-sampler-storage-expressions))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-declared-head-probe-widths-imply-the-cursor-input-widths
  (implies (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
              (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)
         (s03-bit-contact-components-fit-p "start" pre)
         (unsigned-byte-p 10 (4vec->upper (s03-head-contact "ell" pre)))
         (unsigned-byte-p 10 (4vec->lower (s03-head-contact "ell" pre)))
         (unsigned-byte-p 10 (4vec->upper (s03-head-contact "last_q" pre)))
         (unsigned-byte-p 10 (4vec->lower (s03-head-contact "last_q" pre)))
         (unsigned-byte-p 10 (4vec->upper (s03-head-contact "pos" pre)))
         (unsigned-byte-p 10 (4vec->lower (s03-head-contact "pos" pre)))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s03-bit-contact-components-fit-p
                                   s03-four-state-words-fit-the-declared-widths-p)))))

(local (defthmd s03-rewrite-head-contact-through-its-four-state-rails
  (equal (4vec (4vec->upper (s03-head-contact name pre))
               (4vec->lower (s03-head-contact name pre)))
         (s03-head-contact name pre))
  :hints (("Goal" :use ((:instance 4vec-elim (x (s03-head-contact name pre))))
           :in-theory (enable s03-head-contact)))))

(defthm stories260k-fit03-released-nonfaulting-head-clocks-advance-the-saved-cursor
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-head-state-p pre pc age row column)
                  (or (equal pc 98) (equal pc 99))
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (equal pc 99) (equal column 0)))
      (equal (s03-head-saved-cursor next) (s03-scheduled-head-clock pc age row column))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-declared-head-probe-widths-imply-the-cursor-input-widths
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-released-head-contacts-determine-the-cursor-clock-inputs
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-physical-head-edge-updates-the-saved-logit-cursor
                            (ell-u (4vec->upper (s03-head-contact "ell" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (ell-l (4vec->lower (s03-head-contact "ell" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (last-q-u (4vec->upper (s03-head-contact "last_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (last-q-l (4vec->lower (s03-head-contact "last_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (pos-u (4vec->upper (s03-head-contact "pos" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (pos-l (4vec->lower (s03-head-contact "pos" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (start-u (4vec->upper (s03-head-contact "start" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (start-l (4vec->lower (s03-head-contact "start" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))))
           :in-theory (union-theories '(s03-observed-head-cursor-inputs s03-bit-contact-components-fit-p
                                       s03-rewrite-head-contact-through-its-four-state-rails)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
