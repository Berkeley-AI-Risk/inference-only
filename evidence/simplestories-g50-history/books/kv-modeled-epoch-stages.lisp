(in-package "SV")

(include-book "kv-model-publication-from-staging" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The authenticated entry identifies the accepted stage. The layer job
; supplies its own writeback and descriptor-gap clocks.
(defund fq468-attention-modeled-epoch-stage (entry frames stage envs outs)
  (let* ((keys (cdr (assoc-eq :key-source stage)))
         (values (cdr (assoc-eq :value-source stage)))
         (model-keys (fq468-kv-model-source (first keys) (second keys) (first frames)))
         (model-values (fq468-kv-model-source (first values) (second values) (second frames))))
    (fq468-kv-model-publication-source
     (nth 2 entry) (nth 1 entry) model-keys model-values
     (cdr (assoc-eq :key-gap stage)) (cdr (assoc-eq :value-gap stage)) envs outs)))

(defun fq468-attention-modeled-epoch-stages (witnesses frames stages layer envs outs)
  (if (endp witnesses)
      (and (endp frames) (endp stages))
    (let ((calendar (cdr (assoc-eq :cache (car witnesses)))))
      (and (consp frames) (consp stages)
           (fq468-attention-modeled-epoch-stage (nth layer calendar) (car frames) (car stages) envs outs)
           (fq468-attention-modeled-epoch-stages (cdr witnesses) (cdr frames) (cdr stages) layer envs outs)))))

(defthm fq468-modeled-epoch-stages-extend-by-one-further-position
  (let ((entry (nth layer (cdr (assoc-eq :cache witness)))))
    (implies (and (fq468-attention-modeled-epoch-stages witnesses frames stages layer envs outs)
                  (fq468-attention-modeled-epoch-stage entry frame stage envs outs))
             (fq468-attention-modeled-epoch-stages
              (append witnesses (list witness)) (append frames (list frame)) (append stages (list stage))
              layer envs outs)))
  :hints (("Goal"
           :induct (fq468-attention-modeled-epoch-stages witnesses frames stages layer envs outs)
           :in-theory (disable (tau-system) fq468-attention-modeled-epoch-stage nth)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local
 (defun fq468-modeled-epoch-stage-index-induct (position witnesses frames stages)
   (if (or (zp position) (endp witnesses))
       (list frames stages)
     (fq468-modeled-epoch-stage-index-induct
      (1- position) (cdr witnesses) (cdr frames) (cdr stages)))))

(defthm fq468-modeled-epoch-stages-supply-the-selected-positions-source
  (let* ((witness (nth position witnesses))
         (entry (nth layer (cdr (assoc-eq :cache witness)))))
    (implies (and (natp position) (< position (len witnesses))
                  (fq468-attention-modeled-epoch-stages witnesses frames stages layer envs outs))
             (fq468-attention-modeled-epoch-stage
              entry (nth position frames) (nth position stages) envs outs)))
  :hints (("Goal"
           :induct (fq468-modeled-epoch-stage-index-induct position witnesses frames stages)
           :in-theory (e/d (nth) ((tau-system) fq468-attention-modeled-epoch-stage))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)
