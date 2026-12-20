(in-package "SV")

(include-book "layer-successor-kv-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-kv-prefix-array-to-visible-word (layers prefix-array)
  (if (zp layers)
      0
    (let* ((previous (1- layers))
           (selected (loghead 12 (logtail (* 12 previous) prefix-array))))
      (logapp 12 selected (fq468-kv-prefix-array-to-visible-word previous prefix-array)))))

(local (fgl::add-fgl-rewrite fq468-kv-prefix-array-to-visible-word))

(make-event
 '(def-svtv-generalized-thm fq468-kv-visible-prefix-word-algebra
    :svtv fq468-successor-kv-commit-ports :svtv-spec fq468-successor-kv-commit-spec
    :input-vars () :spec-override-vars () :override-vars (prefix-memory)
    :override-var-bindings ((reset-low 1) (clear-low 0) (terminal-low 0) (locked 1) (fault 0)
                            (upstream 0) (endpoint 0))
    :unsigned-byte-hyps t
    :output-vars (prefixes)
    :concl (equal prefixes (fq468-kv-prefix-array-to-visible-word 6 prefix-memory))))

(make-event
 '(def-svtv-to-fsm-thm fq468-g50-live-cache-prefix-output-packs-all-six-physical-registers
    :svtv-spec-thmname fq468-kv-visible-prefix-word-algebra
    :eliminate-override-vars :all :rule-classes nil))
