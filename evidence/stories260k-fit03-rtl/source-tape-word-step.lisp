(in-package "SV")
(include-book "source-tape-configured"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-readback" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svtv/fsm" :dir :system)

(local (defthmd s03-tape-input-values-correspond-to-the-measured-source-probes
  (equal (svexlist-eval *s03-tape-input-equations* env)
         (s03-measured-paths *s03-tape-prior-ports* (mv-nth 1 (s03-work-edge env))))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-tape-prior-ports*))
                 (:instance s03-four-state-list-equal-denotes
                            (xs *s03-tape-input-equations*) (ys (s03-work-low-equations *s03-tape-prior-ports*))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                       (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(defund s03-measured-tape-primitive-inputs (pre)
  (pairlis$ *s260-tape-frame-vars* (s03-measured-paths *s03-tape-prior-ports* pre)))

(local (defthm s03-tape-specialized-composition-is-exact-substitution
  (equal *s03-tape-composed-equations*
         (svexlist-rewrite-top (svexlist-subst (s260-tape-output-equations) *s03-tape-local-bindings*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e svexlist-rewrite-top) (:e svexlist-subst) (:e s260-tape-output-equations))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-evaluate-tape-output-substitution
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst expressions bindings)) env)
         (svexlist-eval expressions (svex-alist-eval bindings env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-configured-tape-step-uses-the-measured-primitive-inputs
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
    (b* (((mv & pre post) (s03-trained-work-edge prior pins)))
      (equal (s03-measured-paths *s03-tape-next-ports* post)
             (svexlist-eval (s260-tape-output-equations) (s03-measured-tape-primitive-inputs pre)))))
  :hints (("Goal"
           :use (stories260k-fit03-configured-tape-edge-denotes-the-sdpx9b-memory-and-read-port
                 (:instance s03-tape-input-values-correspond-to-the-measured-source-probes
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 s03-tape-specialized-composition-is-exact-substitution
                 (:instance s03-evaluate-tape-output-substitution
                            (expressions (s260-tape-output-equations)) (bindings *s03-tape-local-bindings*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s260-tape-frame-vars*) (vals *s03-tape-input-equations*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-measured-tape-primitive-inputs s03-trained-work-edge
                                       (:e pairlis$) (:e svarlist-p) (:e len))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-configured-source-tape-reads-and-updates-exactly-the-addressed-words
  (b* (((mv & pre post) (s03-trained-work-edge prior pins))
       (inputs (s03-measured-tape-primitive-inputs pre))
       (outputs (s03-measured-paths *s03-tape-next-ports* post))
       (write (svex-env-lookup "we" inputs)) (read (svex-env-lookup "re" inputs))
       (slot (svex-env-lookup "slot" inputs)) (pos (svex-env-lookup "pos" inputs))
       (data (svex-env-lookup "d" inputs)) (old (svex-env-lookup "old" inputs))
       (ram (svex-env-lookup "ram" inputs)))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (bitp write) (implies (equal write 1) (unsigned-byte-p 8 slot))
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (and (equal (s260-physical-tape-word probe (car outputs))
                  (if (and (equal write 1) (equal probe slot)) (4vec-concat 9 data 0)
                    (s260-physical-tape-word probe ram)))
           (equal (cadr outputs)
                  (if (equal read 1) (s260-physical-tape-word pos ram) (4vec-concat 9 old 0))))))
  :hints (("Goal"
           :use (s03-configured-tape-step-uses-the-measured-primitive-inputs
                 (:instance s260-eval-tape-output-crop
                            (env (s03-measured-tape-primitive-inputs (mv-nth 1 (s03-trained-work-edge prior pins)))))
                 (:instance s260-four-state-physical-store
                            (env (s03-measured-tape-primitive-inputs (mv-nth 1 (s03-trained-work-edge prior pins)))))
                 (:instance s260-four-state-physical-fetch
                            (env (s03-measured-tape-primitive-inputs (mv-nth 1 (s03-trained-work-edge prior pins))))))
           :in-theory (union-theories '(car-cons cdr-cons mv-nth (:e zp)) (theory 'minimal-theory))))
  :rule-classes nil)
