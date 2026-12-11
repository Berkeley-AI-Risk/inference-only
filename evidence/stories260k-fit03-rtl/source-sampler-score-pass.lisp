(in-package "SV")
(include-book "source-sampler-score-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-local-score-edge (saved index score)
  (s03-sampler-local-clock saved (list 1 0 0 0 1 index score) acl2::*s03-packed-sampling-image*))

(local (defthmd s03-score-pass-total-position
  (equal (nth 7 saved) (cadddr (cddddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-local-score-state-has-the-declared-scalar-widths
  (implies (s03-typed-sampler-registers-p saved)
    (let ((maximum (cadddr saved)) (row (cadr saved)) (total (nth 7 saved)))
      (and (equal (len saved) 18) (4vec-p maximum) (4vec-p row) (4vec-p total)
           (unsigned-byte-p 40 (4vec->upper maximum)) (unsigned-byte-p 40 (4vec->lower maximum))
           (unsigned-byte-p 9 (4vec->upper row)) (unsigned-byte-p 9 (4vec->lower row))
           (unsigned-byte-p 40 (4vec->upper total)) (unsigned-byte-p 40 (4vec->lower total)))))
  :hints (("Goal" :in-theory (union-theories '(s03-typed-sampler-registers-p s03-score-pass-total-position
                                              s03-four-state-words-fit-the-declared-widths-p car-cons cdr-cons
                                              (:e car) (:e cdr) (:e endp) (:e equal) (:e consp))
                                             (theory 'minimal-theory))))))

(defthmd s03-typed-local-score-clock-updates-its-signed-maximum-and-cursor
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                (unsigned-byte-p 9 index) (unsigned-byte-p 40 score)
                (or (equal index 0) (unsigned-byte-p 40 (cadddr saved))))
    (let ((next (s03-local-score-edge saved index score)) (last (equal index 511)))
      (and (s03-typed-sampler-registers-p next)
           (equal (car next) (if last 1 0))
           (equal (cadr next) (if last 0 (cadr saved)))
           (equal (cadddr next) (if (equal index 0) score (s03-maximum-word score (cadddr saved))))
           (unsigned-byte-p 40 (cadddr next))
           (equal (nth 7 next) (if last 0 (nth 7 saved))))))
  :hints (("Goal"
           :use (s03-local-score-state-has-the-declared-scalar-widths
                 (:instance stories260k-fit03-local-score-clock-updates-maximum-and-starts-sampling-at-row-511
                            (seed 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (inputs (list 1 0 0 0 1 index score)) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (e/d (s03-local-score-edge s03-maximum-word)
                           (s03-sampler-local-clock s03-typed-sampler-registers-p logext)))))

(local (defthmd s03-physical-score-update-has-a-four-state-word
  (4vec-p (s03-physical-score-store index score packed))
  :hints (("Goal" :in-theory (enable s03-physical-score-store svexlist-eval-of-cons)))))

(local (defthmd s03-a-row-slice-is-inside-the-cropped-bank
  (implies (and (natp lsb) (<= lsb 20440))
    (equal (loghead 40 (logtail lsb (loghead 20480 word))) (loghead 40 (logtail lsb word))))
  :hints (("Goal" :in-theory (e/d (bitops::logtail-of-loghead bitops::loghead-of-loghead-1)
                                  (loghead logtail))))))

(local (defthmd s03-cropping-the-score-bank-keeps-both-truncated-rails
  (let ((cropped (4vec-concat 20480 packed 0)))
    (and (4vec-p cropped)
         (equal (4vec->upper cropped) (loghead 20480 (4vec->upper packed)))
         (equal (4vec->lower cropped) (loghead 20480 (4vec->lower packed)))))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec-fix 4vec-p 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val)))))

(local (defthmd s03-score-bank-crop-retains-every-physical-row
  (implies (and (unsigned-byte-p 9 probe) (4vec-p packed))
    (equal (s03-read-physical-sampler-row probe (4vec-concat 20480 packed 0))
           (s03-read-physical-sampler-row probe packed)))
  :hints (("Goal"
           :use (s03-cropping-the-score-bank-keeps-both-truncated-rails
                 (:instance 4vec-elim (x (4vec-part-select (s03-sampler-row-lsb probe) 40 packed)))
                 (:instance 4vec-elim (x (4vec-part-select (s03-sampler-row-lsb probe) 40 (4vec-concat 20480 packed 0))))
                 (:instance s03-four-state-row-select-is-two-integer-slices (lsb (s03-sampler-row-lsb probe)))
                 (:instance s03-four-state-row-select-is-two-integer-slices
                            (lsb (s03-sampler-row-lsb probe)) (packed (4vec-concat 20480 packed 0)))
                 (:instance s03-a-row-slice-is-inside-the-cropped-bank
                            (lsb (s03-sampler-row-lsb probe)) (word (4vec->upper packed)))
                 (:instance s03-a-row-slice-is-inside-the-cropped-bank
                            (lsb (s03-sampler-row-lsb probe)) (word (4vec->lower packed))))
           :in-theory (e/d (s03-read-physical-sampler-row s03-sampler-row-lsb unsigned-byte-p integer-range-p)
                           (4vec-part-select 4vec-concat 4vec->upper 4vec->lower 4vec-p 4vec 4vec-equal
                            loghead logtail))
           :do-not '(eliminate-destructors)))))

(defthm stories260k-fit03-local-score-edge-stores-the-addressed-score-and-preserves-other-rows
  (let ((next (s03-local-score-edge saved index score)) (packed (car (cddddr saved))))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                  (unsigned-byte-p 9 index) (unsigned-byte-p 9 probe) (unsigned-byte-p 40 score))
      (equal (s03-read-physical-sampler-row probe (car (cddddr next)))
             (if (equal probe index) score (s03-read-physical-sampler-row probe packed)))))
  :hints (("Goal"
           :use ((:instance s03-physical-score-update-has-a-four-state-word (packed (car (cddddr saved))))
                 s03-local-score-state-has-the-declared-scalar-widths
                 (:instance stories260k-fit03-source-score-store-writes-the-packed-row-and-preserves-all-others
                            (packed (car (cddddr saved))))
                 (:instance s03-score-bank-crop-retains-every-physical-row
                            (packed (s03-physical-score-store index score (car (cddddr saved)))))
                 (:instance stories260k-fit03-local-score-clock-stores-the-measured-score-in-the-physical-row-bank
                            (seed 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-local-score-edge) (theory 'minimal-theory))))
  :rule-classes nil)

(defun s03-run-local-score-pass (words index saved)
  (if (endp words) saved
    (s03-run-local-score-pass (cdr words) (1+ (nfix index)) (s03-local-score-edge saved index (car words)))))

(defthm stories260k-fit03-local-score-pass-sets-the-folded-maximum-and-ends-in-mass-phase
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                (natp index) (<= (+ index (len words)) 512) (s03-score-words-p words)
                (or (equal index 0) (unsigned-byte-p 40 (cadddr saved))))
    (let* ((final (s03-run-local-score-pass words index saved))
           (maximum (if (and (consp words) (equal index 0))
                        (s03-fold-signed-score-maximum (cdr words) (car words))
                      (s03-fold-signed-score-maximum words (cadddr saved))))
           (complete (and (consp words) (equal (+ index (len words)) 512))))
      (and (s03-typed-sampler-registers-p final)
           (equal (cadddr final) maximum)
           (equal (car final) (if complete 1 0))
           (implies complete (and (equal (cadr final) 0) (equal (nth 7 final) 0))))))
  :hints (("Goal" :induct (s03-run-local-score-pass words index saved)
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-typed-sampler-registers-p s03-maximum-word s03-local-score-edge)))
          ("Subgoal *1/2" :use ((:instance s03-typed-local-score-clock-updates-its-signed-maximum-and-cursor
                                          (score (car words))))))
  :rule-classes nil)

(defthm stories260k-fit03-ordered-local-score-clocks-install-their-supplied-score-words
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                (natp index) (<= (+ index (len words)) 512) (s03-score-words-p words)
                (or (equal index 0) (unsigned-byte-p 40 (cadddr saved))) (unsigned-byte-p 9 probe))
    (equal (s03-read-physical-sampler-row probe (car (cddddr (s03-run-local-score-pass words index saved))))
           (if (and (<= index probe) (< probe (+ index (len words))))
               (nth (- probe index) words)
             (s03-read-physical-sampler-row probe (car (cddddr saved))))))
  :hints (("Goal" :induct (s03-run-local-score-pass words index saved)
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-typed-sampler-registers-p s03-read-physical-sampler-row s03-local-score-edge)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-local-score-edge-stores-the-addressed-score-and-preserves-other-rows
                            (score (car words)))
                 (:instance s03-typed-local-score-clock-updates-its-signed-maximum-and-cursor (score (car words))))))
  :rule-classes nil)
