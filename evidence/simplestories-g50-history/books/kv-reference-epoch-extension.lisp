(in-package "SV")

(include-book "kv-modeled-epoch-stages" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "simple-stories-reference-cache-agreement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local
 (defthm fq468-taking-one-more-cache-row-appends-the-next-row
   (implies (natp position)
            (equal (take (+ 1 position) rows)
                   (append (take position rows) (list (nth position rows)))))
   :hints (("Goal"
            :expand ((:with acl2::take-as-append-and-nth (take (+ 1 position) rows)))
            :in-theory (disable (tau-system) take nth)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-modeled-reference-epoch-appends-the-newly-published-position
  (let* ((position (len prefix))
         (past (nth layer (cdr (fq468-simple-stories-reference-tape prefix 0 nil image))))
         (extended (nth layer (cdr (fq468-simple-stories-reference-tape
                                    (append prefix (cons token suffix)) 0 nil image))))
         (entry (nth layer (cdr (assoc-eq :cache witness)))))
    (implies (and (natp layer) (< layer 6)
                  (fq468-attention-modeled-epoch-stages witnesses (take position past) stages layer envs outs)
                  (fq468-attention-modeled-epoch-stage entry (nth position extended) stage envs outs))
             (fq468-attention-modeled-epoch-stages
              (append witnesses (list witness)) (take (+ 1 position) extended) (append stages (list stage))
              layer envs outs)))
  :hints
  (("Goal"
    :use ((:instance fq468-simple-stories-extended-tape-retains-the-ordered-cache-rows-of-its-prefix
            (suffix (cons token suffix)))
          (:instance fq468-taking-one-more-cache-row-appends-the-next-row
            (position (len prefix))
            (rows (nth layer (cdr (fq468-simple-stories-reference-tape
                                   (append prefix (cons token suffix)) 0 nil image)))))
          (:instance fq468-modeled-epoch-stages-extend-by-one-further-position
            (frames (take (len prefix) (nth layer (cdr (fq468-simple-stories-reference-tape prefix 0 nil image)))))
            (frame (nth (len prefix) (nth layer (cdr (fq468-simple-stories-reference-tape
                                                     (append prefix (cons token suffix)) 0 nil image)))))))
    :in-theory (disable (tau-system) fq468-simple-stories-reference-tape fq468-attention-modeled-epoch-stage
                        fq468-attention-modeled-epoch-stages take nth len append)
    :do-not-induct t))
  :rule-classes nil)
