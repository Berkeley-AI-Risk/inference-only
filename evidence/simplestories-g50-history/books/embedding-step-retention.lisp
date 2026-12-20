(in-package "SV")

(include-book "embedding-group-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-embedding-retention-view ()
  (let* ((embed "u_machine.u_machine.u_token_shell.u_fixed_embedding.")
         (reader (concatenate 'string embed "u_tied_group_reader.")))
    `(defsvtv$ fq468-embedding-retention :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string embed "rst_n") reset :cond reset-test :output reset-seen)
          (,(concatenate 'string embed "state_q") phase :cond phase-test :output phase-seen)
          (,(concatenate 'string embed "token_q") token :cond token-test :output token-seen)
          (,(concatenate 'string reader "state_q") group-phase :cond group-phase-test :output group-phase-seen)
          (,(concatenate 'string reader "layer_q") layer :cond layer-test :output layer-seen)
          (,(concatenate 'string reader "job_q") job :cond job-test :output job-seen)
          (,(concatenate 'string reader "group_q") group :cond group-test :output group-seen)
          (,(concatenate 'string reader "valid_lanes_q") lanes :cond lanes-test :output lanes-seen)
          (,(concatenate 'string reader "weight_base_word_q") base :cond base-test :output base-seen)
          (,(concatenate 'string reader "group_words_q") words :cond words-test :output words-seen)
          (,(concatenate 'string reader "group_beats_q") beats :cond beats-test :output beats-seen)))
        (:label rise
         :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string embed "rst_n") rise-reset :cond rise-reset-test :output rise-reset-seen)
          (,(concatenate 'string embed "state_q") rise-phase :cond rise-phase-test :output rise-phase-seen)
          (,(concatenate 'string reader "state_q") rise-group-phase :cond rise-group-phase-test :output rise-group-phase-seen)))
        (:label after
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string embed "rst_n") after-reset :cond after-reset-test :output after-reset-seen))
         :outputs
         ((,(concatenate 'string embed "token_q") next-token)
          (,(concatenate 'string reader "layer_q") next-layer)
          (,(concatenate 'string reader "job_q") next-job)
          (,(concatenate 'string reader "group_q") next-group)
          (,(concatenate 'string reader "valid_lanes_q") next-lanes)
          (,(concatenate 'string reader "weight_base_word_q") next-base)
          (,(concatenate 'string reader "group_words_q") next-words)
          (,(concatenate 'string reader "group_beats_q") next-beats)))))))

(fq468-define-embedding-retention-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-embedding-retention-data)
 (make-event
  '(def-svtv-refinement fq468-embedding-retention fq468-embedding-retention-data
    :svtv-spec fq468-embedding-retention-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-active-token-hold-algebra
    :svtv fq468-embedding-retention :svtv-spec fq468-embedding-retention-spec
    :input-vars () :spec-override-vars () :override-vars (phase token)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (rise-phase phase))
    :unsigned-byte-hyps t :output-vars (next-token)
    :hyp (not (equal phase 0))
    :concl (equal next-token token)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-active-embedding-clock-retains-the-captured-token
    :svtv-spec-thmname fq468-embedding-active-token-hold-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-active-descriptor-hold-algebra
    :svtv fq468-embedding-retention :svtv-spec fq468-embedding-retention-spec
    :input-vars () :spec-override-vars () :override-vars (group-phase layer job group lanes base words beats)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (rise-group-phase group-phase))
    :unsigned-byte-hyps t :output-vars (next-layer next-job next-group next-lanes next-base next-words next-beats)
    :hyp (not (equal group-phase 0))
    :concl (and (equal next-layer layer) (equal next-job job) (equal next-group group) (equal next-lanes lanes)
                (equal next-base base) (equal next-words words) (equal next-beats beats))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-active-group-reader-clock-retains-the-admitted-descriptor
    :svtv-spec-thmname fq468-embedding-active-descriptor-hold-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-embedding-retention-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-embedding-retention-fsm-output-map))) (nth k outs)))

(defund fq468-embedding-retained-token-clock (k envs outs)
  (let ((phase (fq468-embedding-retention-pin 'phase-seen k outs)))
    (and (fq468-clock (fq468-embedding-retention-fsm-constraints) k envs outs)
         (equal (fq468-embedding-retention-pin 'reset-seen k outs) 1)
         (equal (fq468-embedding-retention-pin 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-embedding-retention-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-embedding-retention-pin 'rise-phase-seen (+ 1 k) outs) phase)
         (unsigned-byte-p 4 phase) (not (equal phase 0))
         (unsigned-byte-p 12 (fq468-embedding-retention-pin 'token-seen k outs)))))

(defund fq468-embedding-retained-descriptor-clock (k envs outs)
  (let ((phase (fq468-embedding-retention-pin 'group-phase-seen k outs)))
    (and (fq468-clock (fq468-embedding-retention-fsm-constraints) k envs outs)
         (equal (fq468-embedding-retention-pin 'reset-seen k outs) 1)
         (equal (fq468-embedding-retention-pin 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-embedding-retention-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-embedding-retention-pin 'rise-group-phase-seen (+ 1 k) outs) phase)
         (unsigned-byte-p 3 phase) (not (equal phase 0))
         (unsigned-byte-p 3 (fq468-embedding-retention-pin 'layer-seen k outs))
         (unsigned-byte-p 4 (fq468-embedding-retention-pin 'job-seen k outs))
         (unsigned-byte-p 6 (fq468-embedding-retention-pin 'group-seen k outs))
         (unsigned-byte-p 7 (fq468-embedding-retention-pin 'lanes-seen k outs))
         (unsigned-byte-p 19 (fq468-embedding-retention-pin 'base-seen k outs))
         (unsigned-byte-p 11 (fq468-embedding-retention-pin 'words-seen k outs))
         (unsigned-byte-p 10 (fq468-embedding-retention-pin 'beats-seen k outs)))))

(defund fq468-embedding-retained-descriptor (k outs)
  (list (fq468-embedding-retention-pin 'layer-seen k outs)
        (fq468-embedding-retention-pin 'job-seen k outs)
        (fq468-embedding-retention-pin 'group-seen k outs)
        (fq468-embedding-retention-pin 'lanes-seen k outs)
        (fq468-embedding-retention-pin 'base-seen k outs)
        (fq468-embedding-retention-pin 'words-seen k outs)
        (fq468-embedding-retention-pin 'beats-seen k outs)))

(local (defthm fq468-embedding-retention-phase-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-embedding-retention-next-and-current-probes-agree
  (let ((pins (fq468-embedding-retention-fsm-output-map)))
    (and (equal (cadr (hons-get 'next-token pins)) (cadr (hons-get 'token-seen pins)))
         (equal (cadr (hons-get 'next-layer pins)) (cadr (hons-get 'layer-seen pins)))
         (equal (cadr (hons-get 'next-job pins)) (cadr (hons-get 'job-seen pins)))
         (equal (cadr (hons-get 'next-group pins)) (cadr (hons-get 'group-seen pins)))
         (equal (cadr (hons-get 'next-lanes pins)) (cadr (hons-get 'lanes-seen pins)))
         (equal (cadr (hons-get 'next-base pins)) (cadr (hons-get 'base-seen pins)))
         (equal (cadr (hons-get 'next-words pins)) (cadr (hons-get 'words-seen pins)))
         (equal (cadr (hons-get 'next-beats pins)) (cadr (hons-get 'beats-seen pins)))))
  :hints (("Goal" :in-theory (enable fq468-embedding-retention-fsm-output-map)))
  :rule-classes nil))

(local (defthm fq468-embedding-token-retains-its-identity-on-a-qualified-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-embedding-retained-token-clock k envs outs)
             (equal (fq468-embedding-retention-pin 'token-seen (+ 2 k) outs)
                    (fq468-embedding-retention-pin 'token-seen k outs))))
  :hints (("Goal"
           :use (fq468-embedding-retention-phase-indices fq468-embedding-retention-next-and-current-probes-agree
                 (:instance fq468-g50-active-embedding-clock-retains-the-captured-token
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-embedding-retained-token-clock fq468-embedding-retention-pin
                            fq468-embedding-retention-fsm-output-map fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-embedding-descriptor-retains-its-identity-on-a-qualified-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-embedding-retained-descriptor-clock k envs outs)
             (equal (fq468-embedding-retained-descriptor (+ 2 k) outs)
                    (fq468-embedding-retained-descriptor k outs))))
  :hints (("Goal"
           :use (fq468-embedding-retention-phase-indices fq468-embedding-retention-next-and-current-probes-agree
                 (:instance fq468-g50-active-group-reader-clock-retains-the-admitted-descriptor
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-embedding-retained-descriptor-clock fq468-embedding-retention-pin fq468-embedding-retained-descriptor
                            fq468-embedding-retention-fsm-output-map fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-embedding-retained-token-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-embedding-retained-token-clock k envs outs)
         (fq468-embedding-retained-token-window (1- n) (+ 2 k) envs outs))))

(defun fq468-embedding-retained-descriptor-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-embedding-retained-descriptor-clock k envs outs)
         (fq468-embedding-retained-descriptor-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-embedding-token-follows-the-accepted-start-through-the-live-prefix
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-embedding-retained-token-window n k envs outs)
             (equal (fq468-embedding-retention-pin 'token-seen (fq468-after-clocks n k) outs)
                    (fq468-embedding-retention-pin 'token-seen k outs))))
  :hints (("Goal"
           :induct (fq468-embedding-retained-token-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-embedding-retained-token-window fq468-after-clocks)
                           (fq468-embedding-retained-token-clock fq468-embedding-retention-pin fq468-outputs)))
          ("Subgoal *1/2" :use fq468-embedding-token-retains-its-identity-on-a-qualified-clock))
  :rule-classes nil)

(defthm fq468-g50-embedding-descriptor-follows-the-accepted-group-through-the-live-prefix
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-embedding-retained-descriptor-window n k envs outs)
             (equal (fq468-embedding-retained-descriptor (fq468-after-clocks n k) outs)
                    (fq468-embedding-retained-descriptor k outs))))
  :hints (("Goal"
           :induct (fq468-embedding-retained-descriptor-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-embedding-retained-descriptor-window fq468-after-clocks)
                           (fq468-embedding-retained-descriptor-clock fq468-embedding-retained-descriptor fq468-outputs)))
          ("Subgoal *1/2" :use fq468-embedding-descriptor-retains-its-identity-on-a-qualified-clock))
  :rule-classes nil)
