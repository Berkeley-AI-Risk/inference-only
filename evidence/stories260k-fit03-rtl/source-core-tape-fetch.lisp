(in-package "SV")
(include-book "source-tape-physical-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-normalization"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-core-tape-fetch-names* '("tape_read" "tape_addr"))
(defconst *s03-core-tape-fetch-inputs* '("live" "age" "pc" "pos"))
(defconst *s03-core-tape-fetch-input-paths* (s260-child-paths '("core") *s03-core-tape-fetch-inputs*))
(defconst *s03-core-tape-fetch-output-paths* '(("tape_ram" . "CEB") ("core" . "tape_addr")))

(defun s03-extract-core-tape-fetch-equations (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv err drivers & state moddb aliases)
        (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       ((unless (subsetp-equal *s03-core-tape-fetch-names* (svex-alist-keys drivers)))
        (mv :missing-tape-fetch-driver nil state moddb aliases))
       (terms (with-fast-alist drivers
                (strip-cdrs (svex-alist-extract *s03-core-tape-fetch-names* drivers))))
       ((unless (subsetp-equal (svexlist-vars terms) *s03-core-tape-fetch-inputs*))
        (mv :unexpected-tape-fetch-input nil state moddb aliases)))
    (mv nil terms state moddb aliases)))

(defun s03-core-tape-fetch-equations-event (state)
 (declare (xargs :mode :program :stobjs state))
 (b* (((mv err terms state)
       (with-local-stobj moddb
         (mv-let (err terms state moddb)
           (with-local-stobj aliases
             (mv-let (err terms state moddb aliases)
               (s03-extract-core-tape-fetch-equations state moddb aliases)
               (mv err terms state moddb)))
           (mv err terms state)))))
   (if err (er soft 's03-core-tape-fetch-equations-event "Could not extract the source tape fetch drivers: ~x0" err)
     (value (list 'defconst '*s03-core-tape-fetch-equations* (kwote terms))))))

(make-event (s03-core-tape-fetch-equations-event state))

(local (defthmd s03-the-measured-tape-ram-fetch-ports-follow-the-core-tape-read-address-drivers
  (s03-pre-probe-cut-p *s03-core-tape-fetch-inputs* *s03-core-tape-fetch-input-paths*
                       *s03-core-tape-fetch-output-paths* *s03-core-tape-fetch-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p))
                                            (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-a-live-pc-zero-fetch-addresses-the-in-flight-token-position
  (implies (unsigned-byte-p 7 position)
    (equal (svexlist-eval *s03-core-tape-fetch-equations*
                         (pairlis$ *s03-core-tape-fetch-inputs* (list 1 0 0 position)))
           (list 1 position)))
  :rule-classes nil))

(defthm stories260k-fit03-the-live-pc-zero-intake-clock-fetches-the-current-position-from-the-physical-tape
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (ports (s03-measured-tape-primitive-inputs pre))
       (write (svex-env-lookup "we" ports))
       (slot (svex-env-lookup "slot" ports)))
    (implies (and (bitp (car pins)) (bitp (cadr pins))
                  (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre)
                         (list 1 0 0 position))
                  (bitp write) (implies (equal write 1) (unsigned-byte-p 8 slot))
                  (unsigned-byte-p 7 position) (< position (len tape))
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (equal (s03-saved-tape-fetch next) (nth position tape))))
  :hints (("Goal"
           :use (s03-the-measured-tape-ram-fetch-ports-follow-the-core-tape-read-address-drivers
                 s03-a-live-pc-zero-fetch-addresses-the-in-flight-token-position
                 stories260k-fit03-a-configured-tape-fetch-latches-the-logical-token-into-the-physical-core-input
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-core-tape-fetch-inputs*) (inputs *s03-core-tape-fetch-input-paths*)
                            (outputs *s03-core-tape-fetch-output-paths*) (expressions *s03-core-tape-fetch-equations*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (e/d (s03-trained-work-edge s03-measured-tape-primitive-inputs s03-measured-paths pairlis$
                            svex-env-lookup-of-cons-split
                            4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (s03-source-edge-environment s03-work-edge svexlist-eval svex-env-lookup
                            s03-saved-tape-matches-logical-tape-p s03-saved-tape-fetch))))
  :rule-classes nil)
