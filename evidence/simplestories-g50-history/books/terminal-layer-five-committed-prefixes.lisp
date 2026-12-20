(in-package "SV")

(include-book "terminal-layer-five-kv-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-shell-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-terminal-prefix-link-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label sample :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.kv_committed_prefixes"
      cache-prefixes :cond cache-prefixes-c :output cache-prefixes-seen))
    :outputs
    (("u_machine.u_machine.u_token_shell.private_layer_committed_prefixes_i" shell-prefixes)))))

(def-svtv-data-export fq468-terminal-prefix-link-data)
(make-event
 '(def-svtv-refinement fq468-terminal-prefix-link-ports fq468-terminal-prefix-link-data
    :svtv-spec fq468-terminal-prefix-link-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
(make-event
 '(def-svtv-generalized-thm fq468-terminal-prefix-link-algebra
    :svtv fq468-terminal-prefix-link-ports :svtv-spec fq468-terminal-prefix-link-spec
    :input-vars () :spec-override-vars () :override-vars (cache-prefixes)
    :unsigned-byte-hyps t :output-vars (shell-prefixes)
    :concl (equal shell-prefixes cache-prefixes)))
(make-event
 '(def-svtv-to-fsm-thm fq468-g50-terminal-prefix-wire-carries-the-committed-cache-value
    :svtv-spec-thmname fq468-terminal-prefix-link-algebra
    :eliminate-override-vars :all :rule-classes nil))

(defund fq468-terminal-prefix-link-clock (k envs outs)
  (and (natp k) (< k (len envs))
       (lhprobe-constraintlist-overridemux-eval
        (fq468-terminal-prefix-link-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
       (unsigned-byte-p 72 (fq468-successor-kv-pin 'prefixes k outs))))

(local (defthm fq468-terminal-six-prefixes-follow-the-first-five-and-the-last-commit
  (implies (and (unsigned-byte-p 12 count)
                (fq468-terminal-prefixes-match 5 prefixes count))
           (fq468-terminal-prefixes-match 6
                                          (logapp 60 prefixes (logapp 12 count (logtail 72 prefixes)))
                                          count))
  :hints (("Goal" :in-theory (e/d (fq468-terminal-prefixes-match
                                   bitops::loghead-of-logapp-1 bitops::logtail-of-logapp-1
                                   bitops::logtail-of-logapp-2)
                                  (logapp loghead logtail unsigned-byte-p))
           :expand ((:free (p c) (fq468-terminal-prefixes-match 6 p c))
                    (:free (p c) (fq468-terminal-prefixes-match 5 p c))
                    (:free (p c) (fq468-terminal-prefixes-match 4 p c))
                    (:free (p c) (fq468-terminal-prefixes-match 3 p c))
                    (:free (p c) (fq468-terminal-prefixes-match 2 p c))
                    (:free (p c) (fq468-terminal-prefixes-match 1 p c)))
           :do-not-induct t
           :do-not '(generalize fertilize)))
  :rule-classes nil))

(local (defthm fq468-terminal-shell-and-commit-cache-observe-the-same-six-prefixes
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-terminal-prefix-link-clock k envs outs)
             (equal (fq468-terminal-prefix-pin 'prefixes-seen k outs)
                    (fq468-successor-kv-pin 'prefixes k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-terminal-prefix-wire-carries-the-committed-cache-value (base-cycle k)))
           :in-theory (e/d (fq468-terminal-prefix-link-clock fq468-terminal-prefix-pin fq468-successor-kv-pin
                            fq468-outputs fq468-frame-buffer-pin (:e fq468-terminal-prefix-ports-fsm-output-map)
                            (:e fq468-successor-kv-commit-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            unsigned-byte-p nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-last-layer-commit-supplies-all-six-physical-prefixes-to-the-shell
  (let* ((outs (fq468-outputs envs initst))
         (count (+ 1 position))
         (prefixes (fq468-terminal-prefix-pin 'prefixes-seen k outs)))
    (implies (and (unsigned-byte-p 11 position)
                  (fq468-terminal-prefixes-match 5 prefixes count)
                  (fq468-terminal-prefix-link-clock k envs outs)
                  (fq468-terminal-prefix-link-clock (+ 2 k) envs outs)
                  (fq468-terminal-layer-five-kv-acceptance-clock position k envs outs)
                  (fq468-terminal-layer-five-datapath-commit-clock position k envs outs))
             (fq468-terminal-prefixes-match 6 (fq468-terminal-prefix-pin 'prefixes-seen (+ 2 k) outs) count)))
  :hints (("Goal"
           :use (fq468-g50-terminal-commit-publishes-the-layer-five-prefix-and-clears-the-owner
                 fq468-terminal-shell-and-commit-cache-observe-the-same-six-prefixes
                 (:instance fq468-terminal-shell-and-commit-cache-observe-the-same-six-prefixes
                   (k (+ 2 k)))
                 (:instance fq468-terminal-six-prefixes-follow-the-first-five-and-the-last-commit
                   (count (+ 1 position))
                   (prefixes (fq468-successor-kv-pin 'prefixes k (fq468-outputs envs initst)))))
           :in-theory (e/d (unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs fq468-terminal-prefixes-match (:e fq468-terminal-prefixes-match)
                            fq468-terminal-prefix-pin fq468-successor-kv-pin fq468-terminal-datapath-commit-pin
                            fq468-terminal-prefix-link-clock
                            fq468-terminal-layer-five-kv-acceptance-clock fq468-terminal-layer-five-datapath-commit-clock
                            logapp loghead logtail))
           :do-not-induct t))
  :rule-classes nil)
