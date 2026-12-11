(in-package "SV")
(include-book "source-packet-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svtv/fsm" :dir :system)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-packet-observed-control-values (inputs)
  (svexlist-eval *s03-packet-equations* (pairlis$ *s03-packet-inputs* inputs)))

(local (defthmd s03-evaluate-the-actual-packet-control-substitution
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst expressions bindings)) env)
         (svexlist-eval expressions (svex-alist-eval bindings env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-exact-packet-control-cut-expressions-use-the-compiled-input-bindings
  (equal (svexlist-eval *s03-service-packet-outputs* env)
         (svexlist-eval *s03-packet-equations* (svex-alist-eval *s03-packet-input-substitution* env)))
  :hints (("Goal"
           :use ((:instance s03-evaluate-the-actual-packet-control-substitution
                            (expressions *s03-packet-equations*) (bindings *s03-packet-input-substitution*)))
           :in-theory (union-theories '((:e svexlist-subst) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
  (let ((pre (mv-nth 1 (s03-source-edge env))))
    (equal (s03-measured-paths *s03-packet-output-paths* pre)
           (s03-packet-observed-control-values (s03-measured-paths *s03-packet-inputs* pre))))
  :hints (("Goal"
           :use (stories260k-fit03-source-packet-cut-denotes-the-measured-command-controls
                 s03-exact-packet-control-cut-expressions-use-the-compiled-input-bindings
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths *s03-packet-inputs*))
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths *s03-packet-output-paths*))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-packet-inputs*) (vals (s03-service-low-equations *s03-packet-inputs*))))
           :in-theory (union-theories '(s03-packet-observed-control-values (:e s03-service-low-equations)
                                       (:e s03-known-measured-paths-p) (:e pairlis$) (:e len) (:e svarlist-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (fgl::def-fgl-thm s03-uncancelled-sampled-packet-cut-starts-the-sample-reply
  (implies (and (bitp valid) (bitp sending) (unsigned-byte-p 5 index)
                (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                (unsigned-byte-p 8 crc) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                (unsigned-byte-p 8 length) (unsigned-byte-p 9 winner))
    (let ((outputs (s03-packet-observed-control-values
                    (list 1 valid sending index opcode lo hi crc rx wait length 0 1 1 winner))))
      (implies (equal (nth 1 outputs) 0)
        (equal (nthcdr 2 outputs) (list 0 0 0 1 winner #x81)))))
  :rule-classes nil))

(local (defthmd s03-packet-output-contact-index-one-is-clear
  (equal (nth 1 (s03-measured-paths *s03-packet-output-paths* pre))
         (svex-env-lookup "clear" pre))
  :hints (("Goal" :in-theory (enable s03-measured-paths nth)))))

(defthm stories260k-fit03-uncancelled-done-starts-the-physical-reply-for-the-measured-token
  (let ((pre (mv-nth 1 (s03-source-edge env))))
    (implies (and (bitp valid) (bitp sending) (unsigned-byte-p 5 index)
                  (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                  (unsigned-byte-p 8 crc) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                  (unsigned-byte-p 8 length) (unsigned-byte-p 9 winner)
                  (equal (s03-measured-paths *s03-packet-inputs* pre)
                         (list 1 valid sending index opcode lo hi crc rx wait length 0 1 1 winner))
                  (equal (svex-env-lookup "clear" pre) 0))
      (equal (nthcdr 2 (s03-measured-paths *s03-packet-output-paths* pre))
             (list 0 0 0 1 winner #x81))))
  :hints (("Goal"
           :use (stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
                 s03-uncancelled-sampled-packet-cut-starts-the-sample-reply
                 (:instance s03-packet-output-contact-index-one-is-clear (pre (mv-nth 1 (s03-source-edge env)))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
