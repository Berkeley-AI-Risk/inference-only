(in-package "SV")

(include-book "kv-epoch-position-publication-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-reference-epoch-publications" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(defun fq468-kv-epoch-publication-end (witnesses frontier)
  (if (endp witnesses)
      frontier
    (fq468-kv-epoch-publication-end
     (cdr witnesses) (+ 2 (fq468-kv-epoch-replay-check (car witnesses))))))

(defthm fq468-kv-epoch-publication-histories-compose-at-the-next-position-and-clock
  (implies (natp position)
           (equal (fq468-kv-epoch-position-publication-history
                   (append earlier later) position epoch frontier envs outs)
                  (and (fq468-kv-epoch-position-publication-history
                        earlier position epoch frontier envs outs)
                       (fq468-kv-epoch-position-publication-history
                        later (+ position (len earlier)) epoch
                        (fq468-kv-epoch-publication-end earlier frontier) envs outs))))
  :hints (("Goal"
           :induct (fq468-kv-epoch-position-publication-history earlier position epoch frontier envs outs)
           :in-theory (disable (tau-system) fq468-kv-epoch-position-publication-window fq468-kv-epoch-replay-check)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local
 (defthm fq468-modeled-stage-history-has-one-witness-for-each-frame
   (implies (fq468-attention-modeled-epoch-stages witnesses frames stages layer envs outs)
            (equal (len witnesses) (len frames)))
   :hints (("Goal"
            :induct (fq468-attention-modeled-epoch-stages witnesses frames stages layer envs outs)
            :in-theory (disable (tau-system) fq468-attention-modeled-epoch-stage nth)
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(defthm fq468-modeled-epoch-publications-have-one-witness-per-completed-token
  (let ((histories (cdr (fq468-simple-stories-reference-tape tokens 0 nil image))))
    (implies (fq468-modeled-epoch-layer-publications 6 0 witnesses histories stages envs outs)
             (equal (len witnesses) (len tokens))))
  :hints (("Goal"
           :use ((:instance fq468-modeled-epoch-layer-publications-select-the-history-at-the-requested-layer
                   (count 6) (layer 0) (offset 0)
                   (histories (cdr (fq468-simple-stories-reference-tape tokens 0 nil image))))
                 (:instance fq468-modeled-stage-history-has-one-witness-for-each-frame
                   (layer 0) (stages (nth 0 stages))
                   (frames (nth 0 (cdr (fq468-simple-stories-reference-tape tokens 0 nil image)))))
                 (:instance fq468-reference-epoch-uses-the-entire-layer-history (layer 0))
                 (:instance acl2::len-of-take (n (len tokens))
                   (xs (nth 0 (cdr (fq468-simple-stories-reference-tape tokens 0 nil image))))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '((:e binary-+) (:e natp) (:e <) (:type-prescription len) (:definition nfix)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-one-epoch-publication-window-qualifies-its-singleton-history
   (equal (fq468-kv-epoch-position-publication-history (list witness) position epoch frontier envs outs)
          (fq468-kv-epoch-position-publication-window witness position epoch frontier envs outs))
   :hints (("Goal" :in-theory (disable (tau-system) fq468-kv-epoch-replay-check)))
   :rule-classes nil))

(defthm fq468-g50-next-qualified-step-extends-both-epoch-publication-histories
  (let* ((extended (append prefix (list token)))
         (before (cdr (fq468-simple-stories-reference-tape prefix 0 nil image)))
         (after (cdr (fq468-simple-stories-reference-tape extended 0 nil image)))
         (next-frontier (fq468-kv-epoch-publication-end witnesses frontier)))
    (implies (and (fq468-kv-epoch-position-publication-history witnesses 0 epoch frontier envs outs)
                  (fq468-modeled-epoch-layer-publications 6 0 witnesses before stages envs outs)
                  (fq468-kv-epoch-position-publication-window witness (len prefix) epoch next-frontier envs outs)
                  (fq468-next-epoch-layer-publications 6 0 (len prefix) witness after next-stages envs outs))
             (and (fq468-kv-epoch-position-publication-history
                   (append witnesses (list witness)) 0 epoch frontier envs outs)
                  (fq468-modeled-epoch-layer-publications
                   6 0 (append witnesses (list witness)) after
                   (fq468-append-epoch-layer-stages stages next-stages) envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-modeled-reference-epoch-advances-all-qualified-layer-histories (count 6) (layer 0))
                 (:instance fq468-modeled-epoch-publications-have-one-witness-per-completed-token (tokens prefix))
                 (:instance fq468-kv-epoch-publication-histories-compose-at-the-next-position-and-clock
                   (earlier witnesses) (later (list witness)) (position 0))
                 (:instance fq468-one-epoch-publication-window-qualifies-its-singleton-history
                   (position (len prefix)) (frontier (fq468-kv-epoch-publication-end witnesses frontier))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(acl2::commutativity-of-+ acl2::unicity-of-0 (:definition fix)
                           (:e natp) (:type-prescription len)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-reference-epoch-context (tokens witnesses stages epoch frontier image)
  (list (cons :tape-base 0)
        (cons :tape-epoch epoch)
        (cons :frontier frontier)
        (cons :prior-steps witnesses)
        (cons :published-layer-frames
              (cdr (fq468-simple-stories-reference-tape tokens 0 nil image)))
        (cons :published-layer-stages stages)))

(defund fq468-kv-qualified-reference-epoch-context (context tokens image envs outs)
  (let ((epoch (cdr (assoc-eq :tape-epoch context)))
        (frontier (cdr (assoc-eq :frontier context)))
        (witnesses (cdr (assoc-eq :prior-steps context)))
        (frames (cdr (assoc-eq :published-layer-frames context)))
        (stages (assoc-eq :published-layer-stages context)))
    (and (equal (cdr (assoc-eq :tape-base context)) 0)
         (natp epoch) (natp frontier) stages
         (equal frames (cdr (fq468-simple-stories-reference-tape tokens 0 nil image)))
         (fq468-kv-epoch-position-publication-history witnesses 0 epoch frontier envs outs)
         (fq468-modeled-epoch-layer-publications 6 0 witnesses frames (cdr stages) envs outs))))

(local
 (defthm fq468-empty-reference-epoch-has-empty-publications-at-each-layer
   (fq468-modeled-epoch-layer-publications count layer nil nil nil envs outs)
   :hints (("Goal"
            :induct (fq468-modeled-epoch-layer-publications count layer nil nil nil envs outs)
            :in-theory (union-theories (theory 'minimal-theory)
                          '(fq468-modeled-epoch-layer-publications fq468-attention-modeled-epoch-stages
                            acl2::nth-of-nil (:type-prescription zp) (:e endp) (:e car) (:e cdr)))
            :expand ((fq468-modeled-epoch-layer-publications count layer nil nil nil envs outs)
                     (:free (layer) (fq468-attention-modeled-epoch-stages nil nil nil layer envs outs)))))
   :rule-classes nil))

(defthm fq468-empty-reference-epoch-context-has-no-prior-steps-or-stage-frames
  (implies (and (natp epoch) (natp frontier))
           (fq468-kv-qualified-reference-epoch-context
            (fq468-kv-reference-epoch-context nil nil nil epoch frontier image)
            nil image envs outs))
  :hints (("Goal"
           :use ((:instance fq468-empty-reference-epoch-has-empty-publications-at-each-layer
                   (count 6) (layer 0)))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-kv-reference-epoch-context fq468-kv-qualified-reference-epoch-context
                           fq468-kv-epoch-position-publication-history fq468-simple-stories-reference-tape
                           assoc-equal acl2::car-cons acl2::cdr-cons (:e equal) (:e endp) (:e car) (:e cdr)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-reference-epoch-context-after-step (context prefix token witness next-stages image)
  (fq468-kv-reference-epoch-context
   (append prefix (list token))
   (append (cdr (assoc-eq :prior-steps context)) (list witness))
   (fq468-append-epoch-layer-stages (cdr (assoc-eq :published-layer-stages context)) next-stages)
   (cdr (assoc-eq :tape-epoch context))
   (cdr (assoc-eq :frontier context)) image))

(defthm fq468-g50-next-qualified-step-advances-the-shared-epoch-context
  (let* ((witnesses (cdr (assoc-eq :prior-steps context)))
         (epoch (cdr (assoc-eq :tape-epoch context)))
         (frontier (cdr (assoc-eq :frontier context)))
         (after (cdr (fq468-simple-stories-reference-tape (append prefix (list token)) 0 nil image))))
    (implies (and (fq468-kv-qualified-reference-epoch-context context prefix image envs outs)
                  (fq468-kv-epoch-position-publication-window
                   witness (len prefix) epoch (fq468-kv-epoch-publication-end witnesses frontier) envs outs)
                  (fq468-next-epoch-layer-publications 6 0 (len prefix) witness after next-stages envs outs))
             (fq468-kv-qualified-reference-epoch-context
              (fq468-kv-reference-epoch-context-after-step context prefix token witness next-stages image)
              (append prefix (list token)) image envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-next-qualified-step-extends-both-epoch-publication-histories
                   (witnesses (cdr (assoc-eq :prior-steps context)))
                   (stages (cdr (assoc-eq :published-layer-stages context)))
                   (epoch (cdr (assoc-eq :tape-epoch context)))
                   (frontier (cdr (assoc-eq :frontier context)))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-kv-reference-epoch-context fq468-kv-qualified-reference-epoch-context
                           fq468-kv-reference-epoch-context-after-step
                           assoc-equal acl2::car-cons acl2::cdr-cons (:e equal)))
           :do-not-induct t))
  :rule-classes nil)
