(in-package "SV")
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-read-mux"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-two-cache-instructions-use-their-read-word-as-the-third-argument
  (implies (member-equal bank '(:kc :vc))
    (equal (nth 2 (svexlist-eval (s260-instruction-arguments (if (eq bank :kc) 43 51))
                                 (s03-pre-head-operand-bindings pre)))
           (4vec-concat 64 (4vec-sign-ext 16 (car (s03-measured-paths (list (s03-cache-read-data-path bank)) pre))) 0)))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (e/d (s03-pre-head-operand-bindings s03-cache-read-data-path s03-measured-paths
                            (:e s260-instruction-arguments) (:e s260-operand-paths) (:e s260-operand-sources)
                            svexlist-eval-of-cons svex-eval svex-apply svex-env-lookup nth member-equal)
                           (4vec-concat 4vec-sign-ext))
           :do-not-induct t))))

(local (fgl::def-fgl-thm s03-a-signed-sixteen-bit-cache-value-encodes-the-correct-64-bit-issue-word
  (implies (signed-byte-p 16 word)
    (equal (4vec-concat 64 (4vec-sign-ext 16 (loghead 16 word)) 0) (loghead 64 word)))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-cache-operand-at-issue-encodes-the-signed-cache-word
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (s03-head-contact "pc" pre))
       (raw (car (s03-measured-paths (list (s03-cache-read-data-path bank)) pre))))
    (implies (and (member-equal bank '(:kc :vc)) (equal pc (if (eq bank :kc) 43 51))
                  (signed-byte-p 16 word) (equal raw (loghead 16 word)))
      (equal (nth 2 (s03-measured-paths (s260-operand-outputs) pre)) (loghead 64 word))))
  :hints (("Goal"
           :use (stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                 (:instance s03-the-two-cache-instructions-use-their-read-word-as-the-third-argument
                            (pre (mv-nth 1 (s03-work-edge env))))
                 s03-a-signed-sixteen-bit-cache-value-encodes-the-correct-64-bit-issue-word)
           :cases ((eq bank :kc))
           :in-theory (union-theories '(member-equal (:e equal) (:e natp) (:e <)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
