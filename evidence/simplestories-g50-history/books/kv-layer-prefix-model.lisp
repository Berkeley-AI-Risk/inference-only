(in-package "SV")

(include-book "terminal-layer-five-prefix-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

; At one token position, every earlier layer has published the same
; position plus one. This is the little-endian layout seen by the shell.
(defun fq468-kv-layer-prefix-word (layers published position)
  (if (zp layers)
      0
    (let ((layer (1- layers)))
      (logapp (* 12 layer)
              (fq468-kv-layer-prefix-word layer published position)
              (if (< layer published) (+ 1 position) position)))))

(local (fgl::add-fgl-rewrite fq468-kv-layer-prefix-word))
(local (fgl::add-fgl-rewrite fq468-terminal-prefixes-match))

(fgl::def-fgl-thm fq468-model-cache-prefix-word-starts-from-six-matching-prefixes
  :hyp (and (unsigned-byte-p 11 position) (unsigned-byte-p 72 prefixes)
            (fq468-terminal-prefixes-match 6 prefixes position))
  :concl (equal prefixes (fq468-kv-layer-prefix-word 6 0 position))
  :rule-classes nil)

(fgl::def-fgl-thm fq468-model-cache-prefix-word-advances-at-the-current-layer
  :hyp (and (unsigned-byte-p 3 layer) (< layer 6) (unsigned-byte-p 11 position))
  :concl (let* ((shift (* 12 layer))
                (before (fq468-kv-layer-prefix-word 6 layer position)))
           (and (equal (loghead 12 (logtail shift before)) position)
                (equal (logapp shift before
                               (logapp 12 (+ 1 position) (logtail (+ 12 shift) before)))
                       (fq468-kv-layer-prefix-word 6 (+ 1 layer) position))))
  :rule-classes nil)

(fgl::def-fgl-thm fq468-model-cache-prefix-word-is-complete-after-all-six-layers
  :hyp (unsigned-byte-p 11 position)
  :concl (fq468-terminal-prefixes-match 6 (fq468-kv-layer-prefix-word 6 6 position) (+ 1 position))
  :rule-classes nil)
