(in-package "SV")

(include-book "shell-cleared-epoch-tape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Keep only the accepted writes that add the watched slot to this epoch's
; visible prefix. The two histories can take different numbers of clocks.
(defun fq468-shell-tape-slot-installations (n slot k envs outs)
  (if (zp n)
      nil
    (let* ((after (+ 2 k))
           (suffix (fq468-shell-tape-slot-installations (1- n) slot after envs outs)))
      (if (and (< slot (fq468-tape-pin 'count-seen after outs))
               (not (< slot (fq468-tape-pin 'count-seen k outs))))
          (cons (fq468-shell-tape-write-token slot k envs outs) suffix)
        suffix))))

(local (defun fq468-shell-last-installation (installations prior)
  (if (endp installations)
      prior
    (fq468-shell-last-installation (cdr installations) (car installations)))))

(local (defthm fq468-shell-visible-tape-word-depends-only-on-its-installations
  (equal (fq468-shell-visible-tape-model-word n slot k envs outs prior)
         (fq468-shell-last-installation
          (fq468-shell-tape-slot-installations n slot k envs outs) prior))
  :hints (("Goal"
           :induct (fq468-shell-visible-tape-model-word n slot k envs outs prior)
           :in-theory (disable (tau-system) fq468-tape-pin fq468-shell-tape-write-token)
           :do-not '(generalize eliminate-destructors)))))

(defund fq468-shell-cleared-slot-installations (clear stalls wait slot envs outs)
  (fq468-shell-tape-slot-installations (+ 1 wait) slot (+ 2 (+ 2 clear (* 2 stalls))) envs outs))

(defund fq468-shell-cleared-visible-slot-clocks (clear stalls wait slot envs outs)
  (let* ((last (+ 2 clear (* 2 stalls)))
         (epoch (+ 2 last))
         (read (+ 2 (+ epoch (* 2 wait))))
         (count (fq468-tape-pin 'count-seen read outs)))
    (and (natp clear) (natp stalls) (natp wait) (natp slot)
         (fq468-shell-qualified-clear-pulse clear envs outs)
         (fq468-shell-clear-drain-history stalls (+ 2 clear) envs outs)
         (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1)
         (fq468-shell-live-tape-window (+ 1 wait) epoch envs outs)
         (equal (fq468-shell-tape-count-pin 'fail-seen read outs) 0)
         (natp count) (<= count 2049) (< slot count))))

(local (defthm fq468-zero-offset-keeps-the-natural-tape-slot
  (implies (natp slot) (equal (+ 0 slot) slot))))

(local (defthm fq468-cleared-visible-slot-is-the-last-installation-of-its-epoch
  (let* ((outs (fq468-outputs envs initst))
         (read (+ 2 (+ (+ 2 (+ 2 clear (* 2 stalls))) (* 2 wait))))
         (installations (fq468-shell-cleared-slot-installations clear stalls wait slot envs outs)))
    (implies (fq468-shell-cleared-visible-slot-clocks clear stalls wait slot envs outs)
             (equal (fq468-tape-watched-word slot read outs)
                    (fq468-shell-last-installation installations nil))))
  :hints (("Goal"
           :use ((:instance fq468-g50-cleared-epoch-reference-tape-matches-every-visible-slot
                   (drain-stalls stalls))
                 (:instance fq468-shell-epoch-reference-tape-selects-the-indexed-visible-event
                   (count (fq468-tape-pin 'count-seen
                            (+ 2 (+ (+ 2 (+ 2 clear (* 2 stalls))) (* 2 wait))) (fq468-outputs envs initst)))
                   (slot 0) (index slot) (n (+ 1 wait)) (start (+ 2 (+ 2 clear (* 2 stalls))))
                   (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq468-shell-cleared-visible-slot-clocks fq468-shell-cleared-epoch-tape
                          fq468-shell-cleared-slot-installations
                          fq468-shell-visible-tape-word-depends-only-on-its-installations
                          fq468-zero-offset-keeps-the-natural-tape-slot
                          (:e binary-+) (:e natp)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-matching-slot-installations-after-two-clears-give-the-same-physical-tape-word
  (let* ((left (fq468-outputs left-envs left-initst))
         (right (fq468-outputs right-envs right-initst))
         (left-read (+ 2 (+ (+ 2 (+ 2 left-clear (* 2 left-stalls))) (* 2 left-wait))))
         (right-read (+ 2 (+ (+ 2 (+ 2 right-clear (* 2 right-stalls))) (* 2 right-wait)))))
    (implies (and (fq468-shell-cleared-visible-slot-clocks left-clear left-stalls left-wait slot left-envs left)
                  (fq468-shell-cleared-visible-slot-clocks right-clear right-stalls right-wait slot right-envs right)
                  (equal (fq468-shell-cleared-slot-installations left-clear left-stalls left-wait slot left-envs left)
                         (fq468-shell-cleared-slot-installations right-clear right-stalls right-wait slot right-envs right)))
             (equal (fq468-tape-watched-word slot left-read left)
                    (fq468-tape-watched-word slot right-read right))))
  :hints (("Goal"
           :use ((:instance fq468-cleared-visible-slot-is-the-last-installation-of-its-epoch
                   (envs left-envs) (initst left-initst) (clear left-clear) (stalls left-stalls) (wait left-wait))
                 (:instance fq468-cleared-visible-slot-is-the-last-installation-of-its-epoch
                   (envs right-envs) (initst right-initst) (clear right-clear) (stalls right-stalls) (wait right-wait)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
