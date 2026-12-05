(in-package "SV")
(include-book "centaur/sv/svex/4vec" :dir :system
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(defund ts-row-plane-word (row bits)
  (4vec-part-select (* 32 (nfix row)) 32 bits))

(defund ts-row-plane-install (row word bits)
  (4vec-part-install (* 32 (nfix row)) 32 bits word))

(local (defthm ts-row-plane-word-ignores-repeated-vector-fixing
  (equal (ts-row-plane-word row (4vec-fix bits)) (ts-row-plane-word row bits))
  :hints (("Goal" :in-theory (enable ts-row-plane-word)))))

(local (defthm ts-row-vector-components-of-integers
  (implies (integerp x)
           (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
  :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local (defthm ts-distinct-row-slices-have-no-overlap
  (implies (and (natp row) (natp other-row) (not (equal row other-row)))
           (or (<= (+ 32 (* 32 row)) (* 32 other-row))
               (<= (+ 32 (* 32 other-row)) (* 32 row))))
  :rule-classes nil
  :hints (("Goal" :cases ((< row other-row))))))

(defthmd ts-row-plane-select-of-addressed-write
  (implies (and (natp row) (natp other-row))
           (equal (ts-row-plane-word row (ts-row-plane-install other-row word bits))
                  (if (equal row other-row) (4vec-zero-ext 32 word) (ts-row-plane-word row bits))))
  :hints (("Goal" :cases ((equal row other-row))
           :use (ts-distinct-row-slices-have-no-overlap)
           :in-theory (e/d (ts-row-plane-word ts-row-plane-install
                             4vec-part-select 4vec-part-install
                             4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                             2vec-p 2vec->val bitops::logbitp-of-logapp-split bitops::logbitp-of-logtail
                             bitops::logbitp-of-loghead-split)
                            (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defun ts-row-memory-word (row lo hi)
  (4vec-concat 32 (ts-row-plane-word row lo) (4vec-zero-ext 8 (ts-row-plane-word row hi))))

(defun ts-row-memory-step (we re write-row read-row payload lo hi qlo qhi)
  (list (if (eql we 1) (ts-row-plane-install write-row payload lo) (4vec-fix lo))
        (if (eql we 1)
            (ts-row-plane-install write-row (4vec-part-select 32 8 payload) hi)
          (4vec-fix hi))
        (if (eql re 1) (ts-row-plane-word read-row lo) (4vec-fix qlo))
        (if (eql re 1) (ts-row-plane-word read-row hi) (4vec-fix qhi))))

(local (defthmd ts-split-sampler-word-joins-at-forty-bits
  (equal (4vec-concat 32 (4vec-zero-ext 32 payload)
                          (4vec-zero-ext 8 (4vec-zero-ext 32 (4vec-part-select 32 8 payload))))
         (4vec-zero-ext 40 payload))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                  bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split
                                  bitops::logbitp-of-logtail)
                                 (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))

(defthmd ts-row-memory-writes-only-the-selected-row-and-reads-the-pre-edge-word
  (implies (and (natp row) (natp write-row) (natp read-row))
           (let ((next (ts-row-memory-step we re write-row read-row payload lo hi qlo qhi)))
             (and (equal (ts-row-memory-word row (car next) (cadr next))
                         (if (and (equal we 1) (equal row write-row))
                             (4vec-zero-ext 40 payload)
                           (ts-row-memory-word row lo hi)))
                  (equal (4vec-concat 32 (nth 2 next) (4vec-zero-ext 8 (nth 3 next)))
                         (if (equal re 1) (ts-row-memory-word read-row lo hi)
                           (4vec-concat 32 qlo (4vec-zero-ext 8 qhi)))))))
  :hints (("Goal" :in-theory (enable ts-row-memory-step ts-row-memory-word
                                     ts-row-plane-select-of-addressed-write
                                     ts-split-sampler-word-joins-at-forty-bits))))

(defun ts-row-memory-history (ports snapshot)
  (if (endp ports) snapshot
    (let ((p (car ports)))
      (ts-row-memory-history (cdr ports)
        (ts-row-memory-step (car p) (cadr p) (nth 2 p) (nth 3 p) (nth 4 p)
                            (car snapshot) (cadr snapshot) (nth 2 snapshot) (nth 3 snapshot))))))

(defun ts-row-physical-address-history-p (ports)
  (if (endp ports) t
    (and (natp (nth 2 (car ports))) (natp (nth 3 (car ports)))
         (ts-row-physical-address-history-p (cdr ports)))))

(defun ts-latest-row-value (row initial ports)
  (if (endp ports) initial
    (let ((p (car ports)))
      (ts-latest-row-value row
        (if (and (eql (car p) 1) (equal (nth 2 p) row))
            (4vec-zero-ext 40 (nth 4 p))
          initial)
        (cdr ports)))))

(defthmd ts-row-storage-is-determined-by-the-latest-addressed-write
  (implies (and (natp row) (ts-row-physical-address-history-p ports))
           (let ((final (ts-row-memory-history ports snapshot)))
             (equal (ts-row-memory-word row (car final) (cadr final))
                    (ts-latest-row-value row (ts-row-memory-word row (car snapshot) (cadr snapshot)) ports))))
  :hints (("Goal" :induct (ts-row-memory-history ports snapshot)
           :in-theory (enable ts-row-memory-writes-only-the-selected-row-and-reads-the-pre-edge-word)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-row-memory-writes-only-the-selected-row-and-reads-the-pre-edge-word
                            (we (caar ports)) (re (cadar ports)) (write-row (nth 2 (car ports)))
                            (read-row (nth 3 (car ports))) (payload (nth 4 (car ports)))
                            (lo (car snapshot)) (hi (cadr snapshot)) (qlo (nth 2 snapshot)) (qhi (nth 3 snapshot))))
           :in-theory (disable ts-row-memory-step ts-row-memory-word))))

(defthmd ts-row-read-captures-the-last-write-before-the-read-edge
  (implies (and (natp read-row) (natp write-row) (ts-row-physical-address-history-p prefix))
           (let* ((before (ts-row-memory-history prefix snapshot))
                  (after (ts-row-memory-step we 1 write-row read-row payload
                                             (car before) (cadr before) (nth 2 before) (nth 3 before))))
             (equal (4vec-concat 32 (nth 2 after) (4vec-zero-ext 8 (nth 3 after)))
                    (ts-latest-row-value read-row
                                         (ts-row-memory-word read-row (car snapshot) (cadr snapshot))
                                         prefix))))
  :hints (("Goal" :use ((:instance ts-row-storage-is-determined-by-the-latest-addressed-write
                                  (row read-row) (ports prefix))
                         (:instance ts-row-memory-writes-only-the-selected-row-and-reads-the-pre-edge-word
                                    (row read-row) (re 1)
                                    (lo (car (ts-row-memory-history prefix snapshot)))
                                    (hi (cadr (ts-row-memory-history prefix snapshot)))
                                    (qlo (nth 2 (ts-row-memory-history prefix snapshot)))
                                    (qhi (nth 3 (ts-row-memory-history prefix snapshot)))))
           :in-theory (disable ts-row-memory-history ts-row-memory-step ts-row-memory-word ts-latest-row-value)
           :do-not-induct t)))
