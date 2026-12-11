(in-package "SV")
(include-book "source-head-contact-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-head-memory-control-names*
  '("logit_re" "logit_ra" "logit_we" "logit_wa" "n_re" "n_ra" "n_we"))
(defconst *s03-head-memory-control-inputs* '("pc" "age" "ii" "jj" "live" "store"))
(defconst *s03-head-memory-control-paths* (s260-child-paths '("core") *s03-head-memory-control-names*))
(defconst *s03-head-memory-control-input-paths* (s260-child-paths '("core") *s03-head-memory-control-inputs*))

(defun s03-extract-head-memory-control-terms (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv err drivers & state moddb aliases)
        (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       ((unless (subsetp-equal *s03-head-memory-control-names* (svex-alist-keys drivers)))
        (mv :missing-memory-port-driving-equation nil state moddb aliases))
       (terms (with-fast-alist drivers
                (strip-cdrs (svex-alist-extract *s03-head-memory-control-names* drivers))))
       ((unless (subsetp-equal (svexlist-vars terms) *s03-head-memory-control-inputs*))
        (mv (list :unexpected-memory-port-inputs (svexlist-vars terms)) nil state moddb aliases)))
    (mv nil terms state moddb aliases)))

(defun s03-head-memory-control-event (state)
  (declare (xargs :mode :program :stobjs state))
 (with-local-stobj moddb
   (mv-let (err terms state moddb)
     (with-local-stobj aliases
       (mv-let (err terms state moddb aliases)
         (s03-extract-head-memory-control-terms state moddb aliases)
         (mv err terms state moddb)))
     (if err (er soft 's03-extract-head-memory-control-terms "Could not prepare head memory controls: ~x0" err)
       (value (list 'defconst '*s03-head-memory-control-equations* (kwote terms)))))))

(make-event (s03-head-memory-control-event state))

(local (defthmd s03-the-head-memory-port-observations-follow-their-extracted-equations
  (s03-pre-probe-cut-p *s03-head-memory-control-inputs* *s03-head-memory-control-input-paths*
                       *s03-head-memory-control-paths* *s03-head-memory-control-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(defund s03-described-head-memory-ports (pc age row column live store)
  (let ((read (if (and (equal pc 99) (equal age 0) (equal live 1)) 1 0)))
    (list read (if (equal pc 99) row 0) store row read (if (equal pc 99) column 0) 0)))

(local (fgl::def-fgl-thm s03-head-logit-clear-uses-the-addressed-logit-write-only
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (bitp live) (bitp store))
    (equal (svexlist-eval *s03-head-memory-control-equations*
                         (pairlis$ *s03-head-memory-control-inputs* (list 98 age row 0 live store)))
           (s03-described-head-memory-ports 98 age row 0 live store)))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-head-mac-issues-the-addressed-logit-and-activation-reads-and-retiring-write
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                (bitp live) (bitp store))
    (equal (svexlist-eval *s03-head-memory-control-equations*
                         (pairlis$ *s03-head-memory-control-inputs* (list 99 age row column live store)))
           (s03-described-head-memory-ports 99 age row column live store)))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-logit-head-reads-the-current-dot-and-activation-and-writes-only-the-dot
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (or (equal pc 98) (equal pc 99))
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (equal pc 99) (equal column 0))
                  (bitp live) (bitp store)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                         (list pc age row column live store)))
      (equal (s03-measured-paths *s03-head-memory-control-paths* pre)
             (s03-described-head-memory-ports pc age row column live store))))
  :hints (("Goal"
           :use (s03-the-head-memory-port-observations-follow-their-extracted-equations
                 s03-head-logit-clear-uses-the-addressed-logit-write-only
                 s03-head-mac-issues-the-addressed-logit-and-activation-reads-and-retiring-write
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-head-memory-control-inputs*) (inputs *s03-head-memory-control-input-paths*)
                            (outputs *s03-head-memory-control-paths*) (expressions *s03-head-memory-control-equations*)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
