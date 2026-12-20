(in-package "ACL2")

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defthm fq468-fifo-retained-record-keeps-its-adjusted-rank
  (let* ((remaining (if (equal pop 1) (cdr pending) pending))
         (next (append remaining additions)))
    (implies (and (natp rank) (< rank (len pending))
                  (or (equal pop 0) (equal pop 1)) (<= pop rank))
             (and (natp (- rank pop)) (< (- rank pop) (len next))
                  (equal (nth (- rank pop) next) (nth rank pending)))))
  :hints (("Goal" :cases ((equal pop 1))
           :in-theory (enable nth-of-append)))
  :rule-classes nil)

(defthm fq468-fifo-new-record-is-at-the-tail-after-retirement
  (let* ((remaining (if (equal pop 1) (cdr pending) pending))
         (rank (- (len pending) pop))
         (next (append remaining (list incoming))))
    (implies (and (or (equal pop 0) (equal pop 1)) (<= pop (len pending)))
             (and (natp rank) (< rank (len next)) (equal (nth rank next) incoming))))
  :hints (("Goal" :cases ((equal pop 1))
           :in-theory (enable nth-of-append)))
  :rule-classes nil)
