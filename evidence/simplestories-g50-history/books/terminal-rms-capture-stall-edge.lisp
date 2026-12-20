(in-package "SV")

(include-book "terminal-rms-capture-native" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-terminal-rms-capture-theorem
  fq468-g50-final-rms-capture-stall-holds-cursor-and-exponent
  fq468-final-rms-empty-result-stall-algebra
  (row stored-exp) ((phase 14) (valid 0))
  (result-ready result-transfer next-phase next-row next-fail next-exponent)
  (and (equal result-ready 1) (equal result-transfer 0)
       (equal next-phase 14) (equal next-row row) (equal next-fail 0)
       (equal next-exponent stored-exp)))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-no-write-memory-algebra
     :svtv fq468-head-relay-memory :svtv-spec fq468-head-relay-memory-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((write 0) (memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select (* 16 (- 255 row)) 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (unsigned-byte-p 8 row) (unsigned-byte-p 4096 hi) (unsigned-byte-p 4096 lo)
               (integerp (4vec-part-select (* 16 (- 255 row)) 16 (4vec hi lo))))
     :concl (equal (4vec-part-select (* 16 (- 255 row)) 16 next-memory)
                   (4vec-part-select (* 16 (- 255 row)) 16 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-head-source-holds-without-a-result-transfer
     :svtv-spec-thmname fq468-final-rms-no-write-memory-algebra
     :eliminate-override-vars :all :rule-classes nil)))
