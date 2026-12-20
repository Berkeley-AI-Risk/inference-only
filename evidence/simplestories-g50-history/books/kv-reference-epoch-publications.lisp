(in-package "SV")

(include-book "kv-reference-epoch-layer-histories" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(defthm fq468-modeled-reference-epoch-advances-the-complete-layer-history
  (let* ((extended (append prefix (list token)))
         (before (nth layer (cdr (fq468-simple-stories-reference-tape prefix 0 nil image))))
         (after (nth layer (cdr (fq468-simple-stories-reference-tape extended 0 nil image))))
         (entry (nth layer (cdr (assoc-eq :cache witness)))))
    (implies (and (natp layer) (< layer 6)
                  (fq468-attention-modeled-epoch-stages witnesses before stages layer envs outs)
                  (fq468-attention-modeled-epoch-stage entry (nth (len prefix) after) stage envs outs))
             (fq468-attention-modeled-epoch-stages
              (append witnesses (list witness)) after (append stages (list stage)) layer envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-modeled-reference-epoch-appends-the-newly-published-position (suffix nil))
                 (:instance fq468-reference-epoch-uses-the-entire-layer-history (tokens prefix))
                 (:instance fq468-reference-epoch-uses-the-entire-layer-history
                   (tokens (append prefix (list token)))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(acl2::len-of-append acl2::len-of-cons (:e len) (:e binary-+)
                           acl2::commutativity-of-+ (:definition fix) (:e fix)))
           :do-not-induct t))
  :rule-classes nil)

; Stage records are grouped by layer and ordered by their STEP within each layer.
(defun fq468-modeled-epoch-layer-publications (count layer witnesses histories stages envs outs)
  (if (zp count)
      t
    (and (fq468-attention-modeled-epoch-stages
          witnesses (nth layer histories) (car stages) layer envs outs)
         (fq468-modeled-epoch-layer-publications
          (1- count) (+ 1 layer) witnesses histories (cdr stages) envs outs))))

(defun fq468-next-epoch-layer-publications (count layer position witness histories stages envs outs)
  (if (zp count)
      t
    (and (consp stages)
         (fq468-attention-modeled-epoch-stage
          (nth layer (cdr (assoc-eq :cache witness))) (nth position (nth layer histories))
          (car stages) envs outs)
         (fq468-next-epoch-layer-publications
          (1- count) (+ 1 layer) position witness histories (cdr stages) envs outs))))

(defun fq468-append-epoch-layer-stages (stages next-stages)
  (if (endp next-stages)
      nil
    (cons (append (car stages) (list (car next-stages)))
          (fq468-append-epoch-layer-stages (cdr stages) (cdr next-stages)))))

(local
 (defun fq468-epoch-layer-publication-advance-induct (count layer stages next-stages)
   (if (zp count)
       (list layer stages next-stages)
     (fq468-epoch-layer-publication-advance-induct
      (1- count) (+ 1 layer) (cdr stages) (cdr next-stages)))))

(defthm fq468-modeled-reference-epoch-advances-all-qualified-layer-histories
  (let* ((extended (append prefix (list token)))
         (before (cdr (fq468-simple-stories-reference-tape prefix 0 nil image)))
         (after (cdr (fq468-simple-stories-reference-tape extended 0 nil image))))
    (implies (and (natp count) (natp layer) (<= (+ layer count) 6)
                  (fq468-modeled-epoch-layer-publications count layer witnesses before stages envs outs)
                  (fq468-next-epoch-layer-publications count layer (len prefix) witness after next-stages envs outs))
             (fq468-modeled-epoch-layer-publications
              count layer (append witnesses (list witness)) after
              (fq468-append-epoch-layer-stages stages next-stages) envs outs)))
  :hints (("Goal"
           :induct (fq468-epoch-layer-publication-advance-induct count layer stages next-stages)
           :in-theory (disable (tau-system) fq468-simple-stories-reference-tape
                               fq468-attention-modeled-epoch-stage fq468-attention-modeled-epoch-stages
                               append nth len)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-modeled-reference-epoch-advances-the-complete-layer-history
                   (stages (car stages)) (stage (car next-stages))))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defun fq468-epoch-layer-publication-index-induct (offset count layer stages)
   (if (or (zp offset) (zp count))
       (list layer stages)
     (fq468-epoch-layer-publication-index-induct (1- offset) (1- count) (+ 1 layer) (cdr stages)))))

(defthm fq468-modeled-epoch-layer-publications-select-the-history-at-the-requested-layer
  (implies (and (natp count) (natp offset) (< offset count) (natp layer)
                (fq468-modeled-epoch-layer-publications count layer witnesses histories stages envs outs))
           (fq468-attention-modeled-epoch-stages
            witnesses (nth (+ layer offset) histories) (nth offset stages) (+ layer offset) envs outs))
  :hints (("Goal"
           :induct (fq468-epoch-layer-publication-index-induct offset count layer stages)
           :in-theory (e/d (nth) ((tau-system) fq468-attention-modeled-epoch-stages))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)
