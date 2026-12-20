(in-package "SV")

(include-book "kv-reference-epoch-extension" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defun fq468-kv-chronological-stage-publications (tokens witnesses stages prefix layer image envs outs)
  (if (endp tokens)
      (and (equal tokens nil) (equal witnesses nil) (equal stages nil))
    (let* ((extended (append prefix (list (car tokens))))
           (histories (cdr (fq468-simple-stories-reference-tape extended 0 nil image)))
           (frame (nth (len prefix) (nth layer histories)))
           (entry (nth layer (cdr (assoc-eq :cache (car witnesses))))))
      (and (consp witnesses) (consp stages)
           (fq468-attention-modeled-epoch-stage entry frame (car stages) envs outs)
           (fq468-kv-chronological-stage-publications
            (cdr tokens) (cdr witnesses) (cdr stages) extended layer image envs outs)))))

(local
 (defun fq468-kv-chronological-publication-induct
     (tokens witnesses stages prefix prior-witnesses prior-stages)
   (if (endp tokens)
       (list witnesses stages prefix prior-witnesses prior-stages)
     (fq468-kv-chronological-publication-induct
      (cdr tokens) (cdr witnesses) (cdr stages)
      (append prefix (list (car tokens)))
      (append prior-witnesses (list (car witnesses)))
      (append prior-stages (list (car stages)))))))

(defthm fq468-reference-epoch-history-follows-the-chronological-publications
  (let* ((extended (append prefix tokens))
         (past (nth layer (cdr (fq468-simple-stories-reference-tape prefix 0 nil image))))
         (history (nth layer (cdr (fq468-simple-stories-reference-tape extended 0 nil image)))))
    (implies (and (true-listp prefix) (true-listp prior-witnesses) (true-listp prior-stages)
                  (natp layer) (< layer 6)
                  (fq468-attention-modeled-epoch-stages
                   prior-witnesses (take (len prefix) past) prior-stages layer envs outs)
                  (fq468-kv-chronological-stage-publications
                   tokens witnesses stages prefix layer image envs outs))
             (fq468-attention-modeled-epoch-stages
              (append prior-witnesses witnesses) (take (len extended) history)
              (append prior-stages stages) layer envs outs)))
  :hints (("Goal"
           :induct (fq468-kv-chronological-publication-induct
                    tokens witnesses stages prefix prior-witnesses prior-stages)
           :in-theory (disable (tau-system) fq468-simple-stories-reference-tape
                               fq468-attention-modeled-epoch-stage fq468-attention-modeled-epoch-stages
                               take nth len)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-modeled-reference-epoch-appends-the-newly-published-position
                   (suffix nil) (token (car tokens))
                   (witnesses prior-witnesses) (stages prior-stages)
                   (witness (car witnesses)) (stage (car stages)))
                 (:instance acl2::len-of-append (x prefix) (y (list (car tokens)))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-reference-epoch-builds-its-published-cache-history-from-empty
  (let ((history (nth layer (cdr (fq468-simple-stories-reference-tape tokens 0 nil image)))))
    (implies (and (natp layer) (< layer 6)
                  (fq468-kv-chronological-stage-publications tokens witnesses stages nil layer image envs outs))
             (fq468-attention-modeled-epoch-stages
              witnesses (take (len tokens) history) stages layer envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-reference-epoch-history-follows-the-chronological-publications
                   (prefix nil) (prior-witnesses nil) (prior-stages nil)))
           :in-theory (e/d (fq468-attention-modeled-epoch-stages)
                           ((tau-system) fq468-kv-chronological-stage-publications
                            fq468-simple-stories-reference-tape fq468-attention-modeled-epoch-stage nth len))
           :do-not-induct t))
  :rule-classes nil)
