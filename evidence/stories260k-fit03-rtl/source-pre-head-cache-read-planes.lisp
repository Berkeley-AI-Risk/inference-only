(in-package "SV")
(include-book "source-pre-head-cache-read-saved-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-flat-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/sv/svex/rsh-concat" :dir :system))

(local (defthmd s03-selecting-a-higher-bit-passes-the-first-concatenated-bit
  (implies (posp bit)
    (equal (4vec-part-select bit 1 (4vec-concat 1 low high))
           (4vec-part-select (1- bit) 1 high)))
  :hints (("Goal"
           :in-theory (e/d (4vec-part-select 4vec-rsh-of-concat 2vec-p 2vec->val
                            4vec->lower 4vec->upper 4vec 2vec posp)
                           (4vec-zero-ext 4vec-concat 4vec-rsh))
           :do-not-induct t))))

(local (defthmd s03-one-bit-in-the-packed-cache-word-is-the-low-bit-of-its-register
  (implies (and (natp bit) (< bit (len words)))
    (equal (4vec-part-select bit 1 (s03-cache-read-reassemble-word words))
           (4vec-part-select 0 1 (nth bit words))))
  :hints (("Goal"
           :induct (nth bit words)
           :in-theory (e/d (nth len s03-cache-read-reassemble-word
                            s03-selecting-a-higher-bit-passes-the-first-concatenated-bit
                            s260-read-under-high-extension)
                           (4vec-concat 4vec-part-select))))))

(local (defthm s03-the-cache-read-vector-contains-one-expression-per-plane
  (implies (natp count)
    (equal (len (s03-cache-read-half-q-equations bank half first count)) count))
  :hints (("Goal" :induct (s03-cache-read-half-q-equations bank half first count)
           :in-theory (enable s03-cache-read-half-q-equations len)))))

(local (defun s03-follow-the-cache-read-plane-vector (offset first count)
  (if (or (zp offset) (zp count)) first
    (s03-follow-the-cache-read-plane-vector (1- offset) (1+ (nfix first)) (1- count)))))

(local (defthmd s03-indexing-the-compiled-cache-read-vector-selects-the-named-plane-register
  (implies (and (natp offset) (natp first) (natp count) (< offset count))
    (equal (nth offset (s03-cache-read-half-q-equations bank half first count))
           (car (s03-cache-plane-clock-equations nil
                  (s260-child-paths (s03-cache-indexed-plane bank half (+ first offset)) '("bp_reg_sync"))))))
  :hints (("Goal"
           :induct (s03-follow-the-cache-read-plane-vector offset first count)
           :expand ((s03-cache-read-half-q-equations bank half first count))
           :in-theory (e/d (s03-cache-read-half-q-equations s03-cache-indexed-plane nth)
                           (s03-cache-plane-clock-equations s260-child-paths s260-plane-path))
           :do-not '(generalize)))))

(local (defthmd s03-indexing-evaluated-cache-probes-evaluates-the-selected-probe
  (implies (and (natp offset) (< offset (len forms)))
    (equal (nth offset (svexlist-eval forms saved)) (svex-eval (nth offset forms) saved)))
  :hints (("Goal" :induct (nth offset forms)
           :in-theory (enable nth len svexlist-eval)))))

(local (defund s03-cache-saved-read-register-projects-the-same-expression-p (prefix)
  (let ((eqs (s03-cache-plane-saved-equations prefix))
        (bp (s03-cache-plane-clock-equations nil (s260-child-paths prefix '("bp_reg_sync")))))
    (and (equal (len eqs) 2) (consp bp)
         (s03-composed-core-term-lists-match-p (list (cadr eqs)) (list (car bp)))))))

(local (defun s03-cache-saved-read-registers-project-the-same-expressions-p (prefixes)
  (if (endp prefixes) t
    (and (s03-cache-saved-read-register-projects-the-same-expression-p (car prefixes))
         (s03-cache-saved-read-registers-project-the-same-expressions-p (cdr prefixes))))))

(local (defthmd s03-every-cache-read-contact-projects-its-saved-register
  (s03-cache-saved-read-registers-project-the-same-expressions-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-cache-saved-read-registers-project-the-same-expressions-p)
                                        (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-checked-cache-read-contact-projects-its-saved-register
  (implies (and (member-equal prefix prefixes) (s03-cache-saved-read-registers-project-the-same-expressions-p prefixes))
    (s03-cache-saved-read-register-projects-the-same-expression-p prefix))
  :hints (("Goal"
           :induct (s03-cache-saved-read-registers-project-the-same-expressions-p prefixes)
           :in-theory (union-theories '(s03-cache-saved-read-registers-project-the-same-expressions-p member-equal endp)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-cache-plane-read-contact-evaluates-to-its-saved-register
  (implies (member-equal prefix (s260-cache-planes))
    (equal (svex-eval (car (s03-cache-plane-clock-equations nil
                            (s260-child-paths prefix '("bp_reg_sync")))) saved)
           (cadr (s03-cache-plane-saved-words prefix saved))))
  :hints (("Goal"
           :use (s03-every-cache-read-contact-projects-its-saved-register
                 (:instance s03-each-checked-cache-read-contact-projects-its-saved-register
                            (prefixes (s260-cache-planes)))
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (list (cadr (s03-cache-plane-saved-equations prefix))))
                            (bs (list (car (s03-cache-plane-clock-equations nil
                                           (s260-child-paths prefix '("bp_reg_sync"))))))
                            (env saved))
                 (:instance s03-indexing-evaluated-cache-probes-evaluates-the-selected-probe
                            (offset 1) (forms (s03-cache-plane-saved-equations prefix))))
           :expand ((nth 1 (s03-cache-plane-saved-equations prefix))
                    (nth 1 (svexlist-eval (s03-cache-plane-saved-equations prefix) saved)))
           :in-theory (union-theories '(s03-cache-saved-read-register-projects-the-same-expression-p
                                        s03-cache-plane-saved-words svexlist-eval-of-cons svexlist-eval-nil
                                        nth len len-of-svexlist-eval cons-equal car-cons cdr-cons
                                        (:e len) (:e natp) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-each-bit-of-the-saved-cache-read-word-is-its-selected-physical-plane-register
  (implies (and (member-equal bank '(:kc :vc)) (bitp half) (unsigned-byte-p 4 bit))
    (equal (4vec-part-select bit 1 (s03-cache-saved-half-read-word bank half saved))
           (4vec-part-select 0 1 (cadr (s03-cache-plane-saved-words (s03-cache-indexed-plane bank half bit) saved)))))
  :hints (("Goal"
           :use (s03-a-binary-half-and-defined-bit-name-a-released-cache-plane
                 (:instance s03-a-cache-plane-read-contact-evaluates-to-its-saved-register
                            (prefix (s03-cache-indexed-plane bank half bit)))
                 (:instance s03-indexing-the-compiled-cache-read-vector-selects-the-named-plane-register
                            (offset bit) (first 0) (count 16))
                 (:instance s03-indexing-evaluated-cache-probes-evaluates-the-selected-probe
                            (offset bit) (forms (s03-cache-read-half-q-equations bank half 0 16)))
                 (:instance s03-one-bit-in-the-packed-cache-word-is-the-low-bit-of-its-register
                            (words (svexlist-eval (s03-cache-read-half-q-equations bank half 0 16) saved)))
                 (:instance s260-read-under-high-extension
                            (offset bit) (width 1) (bits 16)
                            (mem (s03-cache-read-reassemble-word
                                   (svexlist-eval (s03-cache-read-half-q-equations bank half 0 16) saved)))
                            (high 0)))
           :in-theory (union-theories '(s03-cache-saved-half-read-word s03-the-cache-read-vector-contains-one-expression-per-plane
                                        len-of-svexlist-eval unsigned-byte-p integer-range-p natp
                                        (:e equal) (:e natp) (:e <) (:e expt) (:e binary-+)
                                        acl2::unicity-of-0 acl2::fix)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
